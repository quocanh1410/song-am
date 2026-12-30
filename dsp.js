// dsp.js – xử lý tín hiệu cho hệ thống thu phát bằng sóng âm (QPSK + OFDM)
// Dùng chung cho trang web và cho bản thử nghiệm Node.
(function (root) {
  const FS = 48000;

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
  // ---------- M-QAM: 4 (= QPSK), 8 (chữ nhật 4×2), 16 (vuông 4×4), mã Gray ----------
  // 2 bit đầu chọn góc phần tư giống hệt QPSK trên lớp (b0 = 1 → I > 0, b1 = 0 → Q > 0);
  // bit sau chọn biên độ: 1 → mức trong (±1), 0 → mức ngoài (±3).
  const MOD = { 4: { b: 2, s: S2 }, 8: { b: 3, s: 1 / Math.sqrt(6) }, 16: { b: 4, s: 1 / Math.sqrt(10) } };
  const MODS = [4, 8, 16];
  function qamMap(bb, M) {
    if (M === 4) return qpskMap(bb[0], bb[1]);
    const si = bb[0] ? 1 : -1, sq = bb[1] ? -1 : 1, ai = bb[2] ? 1 : 3, aq = M === 16 ? (bb[3] ? 1 : 3) : 1, k = MOD[M].s;
    return [si * ai * k, sq * aq * k];
  }
  function qamDemap(re, im, M) {
    if (M === 4) return qpskDemap(re, im);
    const k = MOD[M].s, b = [re >= 0 ? 1 : 0, im >= 0 ? 0 : 1, Math.abs(re) < 2 * k ? 1 : 0];
    if (M === 16) b.push(Math.abs(im) < 2 * k ? 1 : 0);
    return b;
  }
  const qamNearest = (re, im, M) => qamMap(qamDemap(re, im, M), M);
  const qamPoints = M => { const o = []; for (let v = 0; v < M; v++) { const bb = []; for (let i = MOD[M].b - 1; i >= 0; i--) bb.push((v >> i) & 1); o.push({ bits: bb.join(''), p: qamMap(bb, M) }); } return o; };
  function bitsToQam(bits, M) { const b = MOD[M].b, o = []; for (let i = 0; i < bits.length; i += b) { const bb = []; for (let j = 0; j < b; j++) bb.push(bits[i + j] || 0); o.push(qamMap(bb, M)); } return o; }
  const modName = M => M === 4 ? '4-QAM (QPSK)' : M + '-QAM';
  // Dãy huấn luyện riêng cho từng M: bên thu thử cả 3 dãy, dãy nào khớp thì biết M
  const SEED_Q = { 4: 7, 8: 107, 16: 207 }, SEED_O = { 4: 11, 8: 111, 16: 211 };

  function bitsToSyms(bits) { const s = []; for (let i = 0; i < bits.length; i += 2) s.push(qpskMap(bits[i], bits[i + 1] || 0)); return s; }

  // Dãy giả ngẫu nhiên cố định (pilot / training)
  function prngSyms(n, seed) {
    let x = seed >>> 0; const o = [];
    for (let i = 0; i < n; i++) { x = (x * 1103515245 + 12345) >>> 0; const b0 = (x >>> 16) & 1, b1 = (x >>> 17) & 1; o.push(qpskMap(b0, b1)); }
    return o;
  }

  // ---------- Chirp đồng bộ khung ----------
  const LC = 4800, GAP = 2400, TAIL = 4800;
  function chirp(up) {
    const f0 = up ? 1500 : 6500, f1 = up ? 6500 : 1500, T = LC / FS, o = new Float32Array(LC), ramp = 240;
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
  function buildQPSK(text, M) {
    M = MOD[M] ? M : 4;
    const bytes = frameBytes(text, Q.maxBytes), bits = bytesToBits(bytes);
    const train = prngSyms(Q.train, SEED_Q[M]), data = bitsToQam(bits, M), syms = train.concat(data);
    const p0 = LC + GAP, total = p0 + syms.length * Q.L + TAIL, sig = new Float32Array(total);
    sig.set(chirp(true), 0);
    const ramp = 24;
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
    return { mode: 'QPSK', M, mod: modName(M), signal: sig, bytes, bits, syms: data, train, params: qpskParams(syms.length, M) };
  }
  function qpskParams(nsym, M) {
    const vB = FS / Q.L;
    return [['Sóng mang fc', Q.fc + ' Hz'], ['Thời gian 1 ký hiệu tB', (Q.L / FS * 1000) + ' ms'], ['Tốc độ baud vB', vB + ' baud'], ['Điều chế', modName(M) + ' · ' + MOD[M].b + ' bit/ký hiệu'], ['Tốc độ bit vb = ' + MOD[M].b + '·vB', MOD[M].b * vB + ' b/s'], ['Ký hiệu huấn luyện (pilot)', Q.train], ['Số ký hiệu', nsym]];
  }
  function demodQPSK(x, pos) {
    const p0 = pos + LC + GAP, need = n => p0 + n * Q.L;
    const one = (s) => { // tích phân trên cửa sổ bỏ phần đầu (chống tiếng vọng)
      let r = 0, i = 0; const st = p0 + s * Q.L + Q.win0;
      for (let n = 0; n < Q.winL; n++) { const idx = st + n, th = 2 * Math.PI * Q.fc * (idx - pos) / FS; r += x[idx] * Math.cos(th); i += x[idx] * Math.sin(th); }
      return [2 * r / Q.winL, 2 * i / Q.winL];
    };
    if (x.length < need(Q.train + 4)) return { wait: true };
    // Huấn luyện: thử dãy của từng M, dãy khớp cho Y/X gần như hằng số (độ kết dính ≈ 1)
    const Yt = []; for (let s = 0; s < Q.train; s++) Yt.push(one(s));
    let best = null;
    for (const Mc of MODS) {
      const tr = prngSyms(Q.train, SEED_Q[Mc]); let hr = 0, hi = 0, e = 0;
      for (let s = 0; s < Q.train; s++) { const y = Yt[s], t = tr[s], d = t[0] * t[0] + t[1] * t[1], a = (y[0] * t[0] + y[1] * t[1]) / d, b = (y[1] * t[0] - y[0] * t[1]) / d; hr += a; hi += b; e += a * a + b * b; }
      hr /= Q.train; hi /= Q.train; const coh = (hr * hr + hi * hi) / (e / Q.train || 1e-20);
      if (!best || coh > best.coh) best = { M: Mc, hr, hi, coh, tr };
    }
    const M = best.M, nb = MOD[M].b, raw = [], eq = [];
    if (best.hr * best.hr + best.hi * best.hi < 1e-10) return { fail: 'Không thấy tín hiệu' };
    // Cân bằng 4 hệ số (bình phương tối thiểu trên 16 ký hiệu huấn luyện):
    // Y_s = a·X_s + b·X_s* + c·X_{s-1} + d·X_{s-1}*  (tiếng vọng làm ký hiệu trước lọt sang, cửa sổ cắt làm sinh thành phần ảnh X*)
    const tr = best.tr, phi = (X, P) => [X, [X[0], -X[1]], P, [P[0], -P[1]]];
    const rows = tr.map((X, s) => phi(X, s ? tr[s - 1] : [0, 0]));
    const w = cls(rows, Yt) || [[best.hr, best.hi], [0, 0], [0, 0], [0, 0]];
    let psi = 0, prev = tr[Q.train - 1]; const bits = [];
    const dec = (s) => { const y0 = one(s); raw.push(y0);
      const c = Math.cos(psi), sn = Math.sin(psi), y = [y0[0] * c + y0[1] * sn, y0[1] * c - y0[0] * sn];
      const isi = cadd(cmul(w[2], prev), cmul(w[3], [prev[0], -prev[1]])), R = [y[0] - isi[0], y[1] - isi[1]];
      // a·X + b·X* = R  →  hệ 2×2 thực theo u = Re X, v = Im X
      const p = cadd(w[0], w[1]), q = cmul([0, 1], [w[0][0] - w[1][0], w[0][1] - w[1][1]]), det = p[0] * q[1] - q[0] * p[1] || 1e-20;
      const u = (R[0] * q[1] - q[0] * R[1]) / det, v = (p[0] * R[1] - R[0] * p[1]) / det;
      eq.push([u, v]); const bb = qamDemap(u, v, M); bits.push(...bb); const Xh = qamMap(bb, M);
      const Yh = cadd(cadd(cmul(w[0], Xh), cmul(w[1], [Xh[0], -Xh[1]])), isi);
      psi += 0.15 * Math.atan2(y[1] * Yh[0] - y[0] * Yh[1], y[0] * Yh[0] + y[1] * Yh[1]); prev = Xh; };
    const first = Math.ceil(8 / nb);
    for (let s = 0; s < first; s++) dec(Q.train + s);
    const len = bitsToBytes(bits)[0], nsym = Math.ceil((len + 2) * 8 / nb);
    if (x.length < need(Q.train + nsym) + Q.L) return { wait: true, len };
    for (let s = first; s < nsym; s++) dec(Q.train + s);
    return finish('QPSK', bits, raw, eq, { H: w[0], M, mod: modName(M), coh: best.coh, end: need(Q.train + nsym) });
  }
  const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], cadd = (a, b) => [a[0] + b[0], a[1] + b[1]];
  function cls(rows, y) { // bình phương tối thiểu phức: giải (ΦᴴΦ) w = Φᴴ y bằng khử Gauss
    const n = rows[0].length, A = [], B = [];
    for (let i = 0; i < n; i++) { A.push([]); let br = 0, bi = 0;
      for (let j = 0; j < n; j++) { let sr = 0, si = 0; rows.forEach(r => { const p = cmul([r[i][0], -r[i][1]], r[j]); sr += p[0]; si += p[1]; }); A[i].push([sr, si]); }
      rows.forEach((r, k) => { const p = cmul([r[i][0], -r[i][1]], y[k]); br += p[0]; bi += p[1]; }); B.push([br, bi]); }
    for (let i = 0; i < n; i++) A[i][i][0] += 1e-9;
    for (let c = 0; c < n; c++) {
      let pv = c; for (let r = c + 1; r < n; r++) if (Math.hypot(...A[r][c]) > Math.hypot(...A[pv][c])) pv = r;
      [A[c], A[pv]] = [A[pv], A[c]]; [B[c], B[pv]] = [B[pv], B[c]];
      const d = A[c][c], dm = d[0] * d[0] + d[1] * d[1]; if (dm < 1e-30) return null; const inv = [d[0] / dm, -d[1] / dm];
      for (let r = 0; r < n; r++) if (r !== c) { const f = cmul(A[r][c], inv); for (let j = c; j < n; j++) { const p = cmul(f, A[c][j]); A[r][j] = [A[r][j][0] - p[0], A[r][j][1] - p[1]]; } const p = cmul(f, B[c]); B[r] = [B[r][0] - p[0], B[r][1] - p[1]]; }
    }
    return B.map((b, i) => cmul(b, (() => { const d = A[i][i], dm = d[0] * d[0] + d[1] * d[1]; return [d[0] / dm, -d[1] / dm]; })()));
  }

  function finish(mode, bits, raw, eq, extra) {
    const bytes = bitsToBytes(bits), len = bytes[0], data = bytes.slice(1, 1 + len), sum = bytes[1 + len];
    const ok = data.reduce((a, b) => (a + b) & 255, 0) === sum;
    return Object.assign({ mode, ok, text: bytesToText(data), len, bits: bits.slice(0, (len + 2) * 8), raw, eq }, extra);
  }

  // ---------- OFDM ----------
  const O = { N: 1024, G: 512, k0: 48, K: 96, Df: 4, early: 64, maxBytes: 255 };
  O.pilots = []; O.data = [];
  for (let i = 0; i < O.K; i++) (i % O.Df === 0 ? O.pilots : O.data).push(O.k0 + i);
  function ofdmSymbol(map) { // map: Map(k → [re, im]) → mẫu thực N + G
    const re = new Float64Array(O.N), im = new Float64Array(O.N);
    for (const [k, v] of map) { re[k] = v[0]; im[k] = v[1]; re[O.N - k] = v[0]; im[O.N - k] = -v[1]; }
    fft(re, im, true);
    const o = new Float64Array(O.N + O.G);
    for (let n = 0; n < O.G; n++) o[n] = re[O.N - O.G + n];
    for (let n = 0; n < O.N; n++) o[O.G + n] = re[n];
    return o;
  }
  const trainO = (M = 4) => prngSyms(O.K, SEED_O[M]), pilotO = () => prngSyms(O.pilots.length, 23);
  function buildOFDM(text, M) {
    M = MOD[M] ? M : 4; const nb = MOD[M].b;
    const bytes = frameBytes(text, O.maxBytes), bits = bytesToBits(bytes);
    const half = O.data.length / 2, per = half * nb, nd = Math.ceil(bits.length / per), pad = bits.concat(new Array(nd * per - bits.length).fill(0));
    const syms = [], tr = trainO(M), pv = pilotO();
    let m = new Map(); for (let i = 0; i < O.K; i++) m.set(O.k0 + i, tr[i]); const ts = ofdmSymbol(m); syms.push(ts, ts);
    const grid = [];
    for (let s = 0; s < nd; s++) {
      m = new Map(); O.pilots.forEach((k, i) => m.set(k, pv[i]));
      const col = [];
      O.data.forEach((k, i) => { const u = i % half, v = qamMap(pad.slice(s * per + nb * u, s * per + nb * u + nb), M); m.set(k, v); if (i < half) col.push(v); });
      grid.push(col); syms.push(ofdmSymbol(m));
    }
    let peak = 0; for (const s of syms) for (const v of s) peak = Math.max(peak, Math.abs(v));
    const L = O.N + O.G, p0 = LC + GAP, sig = new Float32Array(p0 + syms.length * L + TAIL);
    sig.set(chirp(false), 0);
    syms.forEach((s, j) => { for (let n = 0; n < L; n++) sig[p0 + j * L + n] = 0.9 * s[n] / peak; });
    return { mode: 'OFDM', M, mod: modName(M), signal: sig, bytes, bits, syms: grid.flat(), params: ofdmParams(nd, M) };
  }
  function ofdmParams(nd, M) {
    const dF = FS / O.N, Ts = (O.N + O.G) / FS, vb = O.data.length / 2 * MOD[M].b / Ts;
    return [['N (kích thước IFFT)', O.N], ['G (khoảng bảo vệ)', O.G + ' mẫu = ' + (O.G / FS * 1000).toFixed(2) + ' ms'], ['K (sóng mang có ích)', O.K + ' (' + (O.k0 * dF).toFixed(0) + '–' + ((O.k0 + O.K - 1) * dF).toFixed(0) + ' Hz)'],
      ['Điều chế mỗi sóng mang', modName(M) + ' · ' + MOD[M].b + ' bit'], ['Pilot mỗi symbol (Df = 4)', O.pilots.length], ['Sóng mang dữ liệu', O.data.length + ' (mỗi ký hiệu gửi 2 lần ở 2 tần số)'], ['ΔF', dF.toFixed(3) + ' Hz'], ['Ts = (N+G)/Fs', (Ts * 1000).toFixed(2) + ' ms'], ['vb (dữ liệu)', (vb / 1000).toFixed(2) + ' kb/s'], ['Số symbol', '2 huấn luyện + ' + nd + ' dữ liệu']];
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
    const [r0, i0] = ofdmFFT(x, p0 + off), [r1, i1] = ofdmFFT(x, p0 + L + off);
    // Thử dãy huấn luyện của từng M: dãy đúng cho Ĥ(k) trơn theo k (sóng mang kề nhau gần giống nhau)
    let H = null, M = 4, coh = -1;
    for (const Mc of MODS) {
      const tr = trainO(Mc), Hc = new Map();
      for (let i = 0; i < O.K; i++) { const k = O.k0 + i, t = tr[i], a = (r0[k] + r1[k]) / 2, b = (i0[k] + i1[k]) / 2; Hc.set(k, [a * t[0] + b * t[1], b * t[0] - a * t[1]]); }
      let sr = 0, si = 0, sa = 0;
      for (let k = O.k0 + 1; k < O.k0 + O.K; k++) { const p = Hc.get(k), q = Hc.get(k - 1); sr += p[0] * q[0] + p[1] * q[1]; si += p[1] * q[0] - p[0] * q[1]; sa += Math.hypot(p[0], p[1]) * Math.hypot(q[0], q[1]); }
      const c = Math.hypot(sr, si) / (sa || 1e-20);
      if (c > coh) { coh = c; H = Hc; M = Mc; }
    }
    const nb = MOD[M].b;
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
      const half = O.data.length / 2, Y = O.data.map(k => { const h = H.get(k), r = rAt(k);
        return { y: [re[k], im[k]], he: [h[0] * r[0] - h[1] * r[1], h[0] * r[1] + h[1] * r[0]] }; });
      for (let u = 0; u < half; u++) { // kết hợp 2 bản sao (phân tập tần số, MRC)
        const A = Y[u], B = Y[u + half];
        const nr = A.y[0] * A.he[0] + A.y[1] * A.he[1] + B.y[0] * B.he[0] + B.y[1] * B.he[1];
        const ni = A.y[1] * A.he[0] - A.y[0] * A.he[1] + B.y[1] * B.he[0] - B.y[0] * B.he[1];
        const d = A.he[0] ** 2 + A.he[1] ** 2 + B.he[0] ** 2 + B.he[1] ** 2 || 1e-12;
        raw.push(A.y); const z = [nr / d, ni / d]; eq.push(z);
        bits.push(...qamDemap(z[0], z[1], M));
      }
    };
    decSym(1);
    const len = bitsToBytes(bits)[0], per = O.data.length / 2 * nb, nd = Math.ceil((len + 2) * 8 / per);
    if (x.length < p0 + (nd + 2) * L + L / 2) return { wait: true, len };
    for (let j = 2; j <= nd; j++) decSym(j);
    const Hmag = [...H].map(([k, h]) => [k * FS / O.N, Math.hypot(h[0], h[1])]);
    return finish('OFDM', bits, raw, eq, { Sm, Hmag, M, mod: modName(M), coh, end: p0 + (nd + 2) * L });
  }

  // ---------- Phát hiện chirp bằng tương quan (qua FFT) ----------
  const TPL = { up: chirp(true), down: chirp(false) };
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

  root.DSP = { MOD, MODS, qamPoints, modName, FS, fft, buildQPSK, buildOFDM, decode, detect, resample, Q, O, LC, GAP, bytesToBits, textToBytes };
})(typeof window !== 'undefined' ? window : globalThis);
