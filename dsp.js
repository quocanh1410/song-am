// dsp.js – xử lý tín hiệu cho hệ thống thu phát bằng sóng âm (QPSK + OFDM)
// Dùng chung cho trang web và cho bản thử nghiệm Node.
(function (root) {
  let FS = 48000;

  // ---------- FFT radix-2 (tại chỗ) ----------
  function fft(re, im, inv) {
    const n = re.length;
    for (let i = 1, j = 0; i < n; i++) {
      let bit = n >> 1;
      for (; j & bit; bit >>= 1) j ^= bit;
      j ^= bit;
      if (i < j) { let t = re[i]; re[i] = re[j]; re[j] = t; t = im[i]; im[i] = im[j]; im[j] = t; }
    }
    for (let len = 2; len <= n; len <<= 1) {
      const ang = (inv ? 2 : -2) * Math.PI / len, wr = Math.cos(ang), wi = Math.sin(ang);
      for (let i = 0; i < n; i += len) {
        let cr = 1, ci = 0;
        for (let k = 0; k < len / 2; k++) {
          const a = i + k, b = a + len / 2;
          const xr = re[b] * cr - im[b] * ci, xi = re[b] * ci + im[b] * cr;
          re[b] = re[a] - xr; im[b] = im[a] - xi; re[a] += xr; im[a] += xi;
          const t = cr * wr - ci * wi; ci = cr * wi + ci * wr; cr = t;
        }
      }
    }
    if (inv) for (let i = 0; i < n; i++) { re[i] /= n; im[i] /= n; }
  }
  const nextPow2 = n => { let p = 1; while (p < n) p <<= 1; return p; };

  // ---------- Bit, chữ ----------
  function textToBytes(t) { return Array.from(new TextEncoder().encode(t)); }
  function bytesToText(b) { try { return new TextDecoder('utf-8', { fatal: false }).decode(new Uint8Array(b)); } catch (e) { return ''; } }
  function bytesToBits(bytes) { const o = []; for (const b of bytes) for (let i = 7; i >= 0; i--) o.push((b >> i) & 1); return o; }
  function bitsToBytes(bits) { const o = []; for (let i = 0; i + 7 < bits.length; i += 8) { let v = 0; for (let k = 0; k < 8; k++) v = (v << 1) | bits[i + k]; o.push(v); } return o; }
  function frameBytes(text, maxLen) {
    let chars = Array.from(text), data = textToBytes(text);
    while (data.length > maxLen) { chars.pop(); data = textToBytes(chars.join('')); }
    const sum = data.reduce((a, b) => (a + b) & 255, 0);
    return [data.length, ...data, sum];
  }

  // ---------- QPSK theo lớp: 10→1+j, 00→−1+j, 01→−1−j, 11→1−j ----------
  const S2 = Math.SQRT1_2;
  const QMAP = { '10': [1, 1], '00': [-1, 1], '01': [-1, -1], '11': [1, -1] };
  function qpskMap(b0, b1) { const p = QMAP['' + b0 + b1]; return [p[0] * S2, p[1] * S2]; }
  function qpskDemap(re, im) { // theo góc phần tư
    if (re >= 0 && im >= 0) return [1, 0];
    if (re < 0 && im >= 0) return [0, 0];
    if (re < 0 && im < 0) return [0, 1];
    return [1, 1];
  }
  function nearest(re, im) { const b = qpskDemap(re, im); return qpskMap(b[0], b[1]); }
  function bitsToSyms(bits) { const s = []; for (let i = 0; i < bits.length; i += 2) s.push(qpskMap(bits[i], bits[i + 1] || 0)); return s; }

  // Dãy giả ngẫu nhiên cố định (pilot / training)
  function prngSyms(n, seed) {
    let x = seed >>> 0; const o = [];
    for (let i = 0; i < n; i++) { x = (x * 1103515245 + 12345) >>> 0; const b0 = (x >>> 16) & 1, b1 = (x >>> 17) & 1; o.push(qpskMap(b0, b1)); }
    return o;
  }

  // ---------- Chirp đồng bộ khung ----------
  let LC = 4800, GAP = 2400, TAIL = 4800, CH = [1500, 6500];
  function chirp(up) {
    const f0 = up ? CH[0] : CH[1], f1 = up ? CH[1] : CH[0], T = LC / FS, o = new Float32Array(LC), ramp = Math.round(0.005 * FS);
    for (let n = 0; n < LC; n++) {
      const t = n / FS; let a = 0.9;
      if (n < ramp) a *= 0.5 - 0.5 * Math.cos(Math.PI * n / ramp);
      if (n > LC - ramp) a *= 0.5 - 0.5 * Math.cos(Math.PI * (LC - n) / ramp);
      o[n] = a * Math.sin(2 * Math.PI * (f0 * t + (f1 - f0) * t * t / (2 * T)));
    }
    return o;
  }

  // ---------- QPSK đơn sóng mang ----------
  const Q = { fc: 3000, L: 480, train: 16, win0: 128, winL: 352, maxBytes: 64 };
  function buildQPSK(text) {
    const bytes = frameBytes(text, Q.maxBytes), bits = bytesToBits(bytes);
    const train = prngSyms(Q.train, 7), data = bitsToSyms(bits), syms = train.concat(data);
    const p0 = LC + GAP, total = p0 + syms.length * Q.L + TAIL, sig = new Float32Array(total);
    sig.set(chirp(true), 0);
    const ramp = Math.max(4, Math.round(0.0005 * FS));
    for (let s = 0; s < syms.length; s++) {
      const [I, Qv] = syms[s];
      for (let n = 0; n < Q.L; n++) {
        const idx = p0 + s * Q.L + n, th = 2 * Math.PI * Q.fc * idx / FS;
        let a = 0.9 * S2 * 1.0;
        if (n < ramp) a *= 0.5 - 0.5 * Math.cos(Math.PI * n / ramp);
        if (n > Q.L - ramp) a *= 0.5 - 0.5 * Math.cos(Math.PI * (Q.L - n) / ramp);
        sig[idx] = a * (I * Math.cos(th) + Qv * Math.sin(th));
      }
    }
    return { mode: 'QPSK', signal: sig, bytes, bits, syms: data, train, params: qpskParams(syms.length) };
  }
  function qpskParams(nsym) {
    const vB = FS / Q.L;
    return [['Sóng mang fc', Q.fc + ' Hz'], ['Thời gian 1 ký hiệu tB', +(Q.L / FS * 1000).toFixed(3) + ' ms'], ['Tốc độ baud vB', +vB.toFixed(2) + ' baud'], ['Tốc độ bit vb', +(2 * vB).toFixed(2) + ' b/s'], ['Ký hiệu huấn luyện (pilot)', Q.train], ['Số ký hiệu', nsym]];
  }
  function demodQPSK(x, pos) {
    const p0 = pos + LC + GAP, need = n => p0 + n * Q.L;
    const one = (s) => { // tích phân trên cửa sổ bỏ phần đầu (chống tiếng vọng)
      let r = 0, i = 0; const st = p0 + s * Q.L + Q.win0;
      for (let n = 0; n < Q.winL; n++) { const idx = st + n, th = 2 * Math.PI * Q.fc * (idx - pos) / FS; r += x[idx] * Math.cos(th); i += x[idx] * Math.sin(th); }
      return [2 * r / Q.winL, 2 * i / Q.winL];
    };
    if (x.length < need(Q.train + 4)) return { wait: true };
    const train = prngSyms(Q.train, 7), raw = [], eq = [];
    let hr = 0, hi = 0;
    for (let s = 0; s < Q.train; s++) { const y = one(s), t = train[s]; raw.push(y); // H = Y/X
      const d = t[0] * t[0] + t[1] * t[1]; hr += (y[0] * t[0] + y[1] * t[1]) / d; hi += (y[1] * t[0] - y[0] * t[1]) / d; }
    hr /= Q.train; hi /= Q.train;
    const hm = hr * hr + hi * hi; if (hm < 1e-10) return { fail: 'Không thấy tín hiệu' };
    let psi = 0; const bits = [];
    const dec = (s) => { const y = one(s); raw.push(y);
      let zr = (y[0] * hr + y[1] * hi) / hm, zi = (y[1] * hr - y[0] * hi) / hm;
      const c = Math.cos(psi), sn = Math.sin(psi); const ar = zr * c + zi * sn, ai = zi * c - zr * sn;
      const nn = nearest(ar, ai); psi += 0.15 * Math.atan2(ai * nn[0] - ar * nn[1], ar * nn[0] + ai * nn[1]);
      eq.push([ar, ai]); const b = qpskDemap(ar, ai); bits.push(b[0], b[1]); };
    for (let s = 0; s < 4; s++) dec(Q.train + s);
    const len = bitsToBytes(bits)[0], nsym = (len + 2) * 4;
    if (x.length < need(Q.train + nsym) + Q.L) return { wait: true, len };
    for (let s = 4; s < nsym; s++) dec(Q.train + s);
    return finish('QPSK', bits, raw.slice(Q.train), eq, { H: [hr, hi], end: need(Q.train + nsym) });
  }

  function finish(mode, bits, raw, eq, extra) {
    const bytes = bitsToBytes(bits), len = bytes[0], data = bytes.slice(1, 1 + len), sum = bytes[1 + len];
    const ok = data.reduce((a, b) => (a + b) & 255, 0) === sum;
    return Object.assign({ mode, ok, text: bytesToText(data), len, bits: bits.slice(0, (len + 2) * 8), raw, eq }, extra);
  }

  // ---------- OFDM ----------
  const O = { N: 1024, G: 512, k0: 48, K: 96, Df: 4, early: 64, rep: true, U: 36, maxBytes: 255 };
  function layoutO() { O.pilots = []; O.data = []; for (let i = 0; i < O.K; i++) (O.Df > 0 && i % O.Df === 0 ? O.pilots : O.data).push(O.k0 + i); O.U = O.rep ? Math.floor(O.data.length / 2) : O.data.length; }
  layoutO();
  function ofdmSymbol(map) { // map: Map(k → [re, im]) → mẫu thực N + G
    const re = new Float64Array(O.N), im = new Float64Array(O.N);
    for (const [k, v] of map) { re[k] = v[0]; im[k] = v[1]; re[O.N - k] = v[0]; im[O.N - k] = -v[1]; }
    fft(re, im, true);
    const o = new Float64Array(O.N + O.G);
    for (let n = 0; n < O.G; n++) o[n] = re[O.N - O.G + n];
    for (let n = 0; n < O.N; n++) o[O.G + n] = re[n];
    return o;
  }
  const trainO = () => prngSyms(O.K, 11), pilotO = () => prngSyms(O.pilots.length, 23);
  function buildOFDM(text) {
    const bytes = frameBytes(text, O.maxBytes), bits = bytesToBits(bytes);
    const half = O.U, per = half * 2, nd = Math.ceil(bits.length / per), pad = bits.concat(new Array(nd * per - bits.length).fill(0));
    const syms = [], tr = trainO(), pv = pilotO();
    let m = new Map(); for (let i = 0; i < O.K; i++) m.set(O.k0 + i, tr[i]); const ts = ofdmSymbol(m); syms.push(ts, ts);
    const grid = [];
    for (let s = 0; s < nd; s++) {
      m = new Map(); O.pilots.forEach((k, i) => m.set(k, pv[i]));
      const col = [];
      O.data.forEach((k, i) => { const u = i % half, v = qpskMap(pad[s * per + 2 * u], pad[s * per + 2 * u + 1]); m.set(k, v); if (i < half) col.push(v); });
      grid.push(col); syms.push(ofdmSymbol(m));
    }
    let peak = 0; for (const s of syms) for (const v of s) peak = Math.max(peak, Math.abs(v));
    const L = O.N + O.G, p0 = LC + GAP, sig = new Float32Array(p0 + syms.length * L + TAIL);
    sig.set(chirp(false), 0);
    syms.forEach((s, j) => { for (let n = 0; n < L; n++) sig[p0 + j * L + n] = 0.9 * s[n] / peak; });
    return { mode: 'OFDM', signal: sig, bytes, bits, syms: grid.flat(), params: ofdmParams(nd) };
  }
  function ofdmParams(nd) {
    const dF = FS / O.N, Ts = (O.N + O.G) / FS, vb = 2 * O.U / Ts;
    return [['N (kích thước IFFT)', O.N], ['G (khoảng bảo vệ)', O.G + ' mẫu = ' + (O.G / FS * 1000).toFixed(2) + ' ms'], ['K (sóng mang có ích)', O.K + ' (' + (O.k0 * dF).toFixed(0) + '–' + ((O.k0 + O.K - 1) * dF).toFixed(0) + ' Hz)'],
      ['Pilot mỗi symbol (Df = ' + O.Df + ')', O.pilots.length], ['Sóng mang dữ liệu', O.data.length + (O.rep ? ' (mỗi ký hiệu gửi 2 lần ở 2 tần số)' : ' (không lặp)')], ['ΔF = Fs/N', dF.toFixed(3) + ' Hz'], ['Ts = (N+G)/Fs', (Ts * 1000).toFixed(2) + ' ms'], ['vb (dữ liệu)', (vb / 1000).toFixed(2) + ' kb/s'], ['Số symbol', '2 huấn luyện + ' + nd + ' dữ liệu']];
  }
  function ofdmFFT(x, st) {
    const re = new Float64Array(O.N), im = new Float64Array(O.N);
    for (let n = 0; n < O.N; n++) re[n] = x[st + n] || 0;
    fft(re, im, false); return [re, im];
  }
  function demodOFDM(x, pos) {
    const L = O.N + O.G, p0 = pos + LC + GAP, off = O.G - O.early;
    if (x.length < p0 + 3 * L + L) return { wait: true };
    // Đồng bộ theo GI (thuật toán của thầy) quanh symbol huấn luyện – để hiển thị
    const Sm = [];
    for (let d = -300; d <= 300; d += 4) { let s = 0; const m = p0 + d; for (let i = 0; i < O.G; i++) s += (x[m + i] || 0) * (x[m + i + O.N] || 0); Sm.push([d, s]); }
    // Ước lượng kênh từ symbol huấn luyện
    const tr = trainO(), [r0, i0] = ofdmFFT(x, p0 + off), [r1, i1] = ofdmFFT(x, p0 + L + off), H = new Map();
    for (let i = 0; i < O.K; i++) { const k = O.k0 + i, t = tr[i], a = (r0[k] + r1[k]) / 2, b = (i0[k] + i1[k]) / 2; H.set(k, [a * t[0] + b * t[1], b * t[0] - a * t[1]]); }
    const pv = pilotO(), bits = [], raw = [], eq = [];
    const decSym = (j) => {
      const [re, im] = ofdmFFT(x, p0 + (j + 1) * L + off);
      // tỉ số pilot so với kênh huấn luyện, nội suy tuyến tính theo tần số
      const rp = O.pilots.map((k, i) => { const h = H.get(k), y = [re[k], im[k]], t = pv[i];
        const hx = [h[0] * t[0] - h[1] * t[1], h[0] * t[1] + h[1] * t[0]], d = hx[0] * hx[0] + hx[1] * hx[1] || 1e-12;
        return [k, (y[0] * hx[0] + y[1] * hx[1]) / d, (y[1] * hx[0] - y[0] * hx[1]) / d]; });
      // khớp pha tuyến tính theo k (lệch đồng hồ) + biên độ trung bình
      let sr = 0, si = 0, dks = 0; for (let i = 1; i < rp.length; i++) { const [k1, a1, b1] = rp[i], [k0, a0, b0] = rp[i - 1];
        sr += a1 * a0 + b1 * b0; si += b1 * a0 - a1 * b0; dks += k1 - k0; }
      const slope = Math.atan2(si, sr) / (dks / (rp.length - 1)), kc = (O.k0 + O.k0 + O.K - 1) / 2;
      let cr = 0, ci = 0, amp = 0; for (const [k, a, b] of rp) { const ph = -slope * (k - kc); cr += a * Math.cos(ph) - b * Math.sin(ph); ci += a * Math.sin(ph) + b * Math.cos(ph); amp += Math.hypot(a, b); }
      const ph0 = Math.atan2(ci, cr); amp /= rp.length;
      const rAt = k => { const ph = ph0 + slope * (k - kc); return [amp * Math.cos(ph), amp * Math.sin(ph)]; };
      const half = O.U, Y = O.data.map(k => { const h = H.get(k), r = rAt(k);
        return { y: [re[k], im[k]], he: [h[0] * r[0] - h[1] * r[1], h[0] * r[1] + h[1] * r[0]] }; });
      for (let u = 0; u < half; u++) { // gộp các bản sao (phân tập tần số, MRC); không lặp thì chính là ZF
        const cp = O.rep ? [Y[u], Y[u + half]] : [Y[u]]; let nr = 0, ni = 0, d = 0;
        for (const A of cp) { nr += A.y[0] * A.he[0] + A.y[1] * A.he[1]; ni += A.y[1] * A.he[0] - A.y[0] * A.he[1]; d += A.he[0] ** 2 + A.he[1] ** 2; }
        d = d || 1e-12; raw.push(cp[0].y); const z = [nr / d, ni / d]; eq.push(z);
        const bb = qpskDemap(z[0], z[1]); bits.push(bb[0], bb[1]);
      }
    };
    decSym(1);
    const len = bitsToBytes(bits)[0], per = 2 * O.U, nd = Math.ceil((len + 2) * 8 / per);
    if (x.length < p0 + (nd + 2) * L + L / 2) return { wait: true, len };
    for (let j = 2; j <= nd; j++) decSym(j);
    const Hmag = [...H].map(([k, h]) => [k * FS / O.N, Math.hypot(h[0], h[1])]);
    return finish('OFDM', bits, raw, eq, { Sm, Hmag, end: p0 + (nd + 2) * L });
  }


  // ---------- Cấu hình thông số (hai bên phải giống nhau) ----------
  const DEF = { fs: 48000, fc: 3000, tb: 10, N: 1024, G: 512, f0: 2250, K: 96, Df: 4, rep: 1 };
  function configure(c) {
    c = Object.assign({}, DEF, c || {});
    FS = c.fs; LC = Math.round(0.1 * FS); GAP = Math.round(0.05 * FS); TAIL = LC;
    CH = [Math.min(1500, 0.1 * FS), Math.min(6500, 0.42 * FS)];
    Q.fc = c.fc; Q.L = Math.max(8, Math.round(c.tb * FS / 1000));
    Q.win0 = Math.round(Q.L * 128 / 480);
    const cyc = Math.floor((Q.L - Q.win0) * Q.fc / FS);           // số chu kỳ sóng mang nguyên trong cửa sổ
    Q.winL = cyc >= 1 ? Math.min(Q.L - Q.win0, Math.round(cyc * FS / Q.fc)) : Q.L - Q.win0;
    O.N = c.N; O.G = c.G; O.Df = c.Df; O.rep = !!+c.rep; O.early = Math.min(64, Math.floor(O.G / 4));
    O.k0 = Math.max(1, Math.round(c.f0 * O.N / FS)); O.K = Math.max(2, Math.min(c.K, O.N / 2 - 1 - O.k0)); layoutO();
    TPL = { up: chirp(true), down: chirp(false) };
    Object.assign(root.DSP, { FS, LC, GAP, cfg: c });
    return c;
  }
  function check(c) { // cảnh báo thông số không hợp lý
    const w = [], L = Math.round(c.tb * c.fs / 1000), cyc = c.fc * c.tb / 1000;
    if (c.fc >= c.fs / 2) w.push('fc phải nhỏ hơn Fs/2 = ' + c.fs / 2 + ' Hz (Nyquist).');
    else if (c.fc > 0.4 * c.fs) w.push('fc quá gần Fs/2: sóng mang chỉ còn ' + (c.fs / c.fc).toFixed(1) + ' mẫu/chu kỳ.');
    if (c.fc < 500) w.push('fc dưới 500 Hz: loa điện thoại phát rất yếu.');
    if (c.fc > 8000) w.push('fc trên 8 kHz: loa/micro suy hao mạnh, dễ mất tín hiệu.');
    if (cyc < 4) w.push('tB chỉ chứa ' + cyc.toFixed(1) + ' chu kỳ sóng mang (nên ≥ 4).');
    if (c.tb < 3) w.push('tB < 3 ms: ngắn hơn tiếng vọng trong phòng, dễ bị nhiễu liên ký hiệu.');
    if (L < 16) w.push('tB chỉ có ' + L + ' mẫu.');
    const dF = c.fs / c.N, k0 = Math.round(c.f0 / dF), top = (k0 + c.K - 1) * dF;
    if (k0 + c.K >= c.N / 2) w.push('OFDM: dải sóng mang vượt Fs/2, K bị cắt còn ' + Math.max(2, c.N / 2 - 1 - k0) + '.');
    if (top > 8000) w.push('OFDM: sóng mang cao nhất ' + top.toFixed(0) + ' Hz, trên 8 kHz dễ bị suy hao.');
    if (c.G / c.fs * 1000 < 4) w.push('OFDM: GI = ' + (c.G / c.fs * 1000).toFixed(1) + ' ms, ngắn hơn tiếng vọng trong phòng → dễ ISI.');
    if (c.Df < 2 || c.Df >= c.K) w.push('OFDM: Df nên từ 2 đến K/2.');
    if (c.Df > 8) w.push('OFDM: pilot thưa (Df > 8) → bám pha kém.');
    if (dF < 10) w.push('OFDM: Δf = ' + dF.toFixed(1) + ' Hz rất nhỏ, nhạy với lệch đồng hồ.');
    return w;
  }

  // ---------- Phát hiện chirp bằng tương quan (qua FFT) ----------
  let TPL = { up: chirp(true), down: chirp(false) };
  function correlate(x, tpl) {
    const n = nextPow2(x.length + tpl.length), ar = new Float64Array(n), ai = new Float64Array(n), br = new Float64Array(n), bi = new Float64Array(n);
    ar.set(x); for (let i = 0; i < tpl.length; i++) br[i] = tpl[tpl.length - 1 - i];
    fft(ar, ai, false); fft(br, bi, false);
    for (let i = 0; i < n; i++) { const r = ar[i] * br[i] - ai[i] * bi[i], im = ar[i] * bi[i] + ai[i] * br[i]; ar[i] = r; ai[i] = im; }
    fft(ar, ai, true);
    const out = new Float32Array(x.length);
    for (let m = 0; m < x.length; m++) out[m] = ar[m + tpl.length - 1] || 0;
    return out;
  }
  function detect(x, from) {
    from = from || 0; const seg = x.subarray(from);
    if (seg.length < LC * 2) return null;
    let te = 0; for (const v of TPL.up) te += v * v; te = Math.sqrt(te);
    // năng lượng trượt
    const c2 = new Float64Array(seg.length + 1); for (let i = 0; i < seg.length; i++) c2[i + 1] = c2[i] + seg[i] * seg[i];
    let best = null, this_ = null;
    for (const [type, tpl] of [['QPSK', TPL.up], ['OFDM', TPL.down]]) {
      const c = correlate(seg, tpl);
      let first = -1;
      for (let m = 0; m + LC <= seg.length; m++) {
        const e = Math.sqrt(c2[m + LC] - c2[m]) * te; if (e < 1e-9) continue;
        const sc = c[m] / e;
        if (first < 0 && sc > 0.4) first = m;
        if (first >= 0) { // cực đại cục bộ trong 1 độ dài chirp sau điểm vượt ngưỡng
          if (m > first + LC) break;
          if (!this_ || sc > this_.score) this_ = { type, pos: m + from, score: sc };
        }
      }
      if (this_ && (!best || this_.pos < best.pos - LC / 2 || (Math.abs(this_.pos - best.pos) <= LC / 2 && this_.score > best.score))) best = this_;
      this_ = null;
    }
    return best;
  }

  function decode(x, from) {
    const d = detect(x, from); if (!d) return { none: true };
    const r = d.type === 'QPSK' ? demodQPSK(x, d.pos) : demodOFDM(x, d.pos);
    return Object.assign(r, { detect: d });
  }

  // Lấy mẫu lại về 48 kHz (nội suy tuyến tính)
  function resample(x, fsIn) {
    if (fsIn === FS) return x;
    const n = Math.floor(x.length * FS / fsIn), o = new Float32Array(n), r = fsIn / FS;
    for (let i = 0; i < n; i++) { const t = i * r, k = Math.floor(t), f = t - k; o[i] = (x[k] || 0) * (1 - f) + (x[k + 1] || 0) * f; }
    return o;
  }

  root.DSP = { configure, check, DEF,  FS, fft, buildQPSK, buildOFDM, decode, detect, resample, Q, O, LC, GAP, bytesToBits, textToBytes };
})(typeof window !== 'undefined' ? window : globalThis);
