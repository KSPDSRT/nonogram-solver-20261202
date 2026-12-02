import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Grid cells: 0 unknown, 1 filled, 2 empty. Deterministic: work/node budgets only, no clock.
let WORK = 0, NODES = 0;
const WORK_CAP = 100000, NODE_CAP = 3000;
const NEG = -1e100;
const lse = (a, b) => {
  if (a === NEG) return b;
  if (b === NEG) return a;
  const m = Math.max(a, b);
  return m + Math.log(Math.exp(a - m) + Math.exp(b - m));
};

function solveLine(ln, clue, out) {
  const n = ln.length, k = clue.length;
  const eB = new Int32Array(n + 1), fB = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) { eB[i + 1] = eB[i] + (ln[i] === 2 ? 1 : 0); fB[i + 1] = fB[i] + (ln[i] === 1 ? 1 : 0); }
  const noE = (a, b) => eB[b] - eB[a] === 0, noF = (a, b) => fB[b] - fB[a] === 0;
  const W = n + 1, fwd = new Uint8Array((k + 1) * W);
  for (let i = 0; i <= n; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let ok = fwd[j * W + i - 1] === 1 && ln[i - 1] !== 1;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) ok = j === 1 ? fwd[s] === 1 : s >= 1 && ln[s - 1] !== 1 && fwd[(j - 1) * W + s - 1] === 1;
      fwd[j * W + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + n] !== 1) return false;
  const W2 = n + 2, bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= n; i++) bwd[k * W2 + i] = noF(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let ok = ln[i] !== 1 && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= n && noE(i, e)) ok = j === k - 1 ? bwd[k * W2 + e] === 1 : e < n && ln[e] !== 1 && bwd[(j + 1) * W2 + e + 1] === 1;
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const canE = new Uint8Array(n), mark = new Int32Array(n + 1);
  for (let c = 0; c < n; c++) {
    if (ln[c] === 1) continue;
    for (let j = 0; j <= k; j++) if (fwd[j * W + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE[c] = 1; break; }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      if (!noE(s, s + len)) continue;
      if (!(j === 0 ? fwd[s] === 1 : s >= 1 && ln[s - 1] !== 1 && fwd[j * W + s - 1] === 1)) continue;
      const e = s + len;
      if (!(j === k - 1 ? bwd[k * W2 + e] === 1 : e < n && ln[e] !== 1 && bwd[(j + 1) * W2 + e + 1] === 1)) continue;
      mark[s]++; mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < n; c++) {
    run += mark[c];
    const f = run > 0, e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? 0 : f ? 1 : 2;
  }
  return true;
}

function clueOf(cells) {
  const out = [];
  let r = 0;
  for (const c of cells) {
    if (c === 1) r++;
    else if (r > 0) { out.push(r); r = 0; }
  }
  if (r > 0) out.push(r);
  return out;
}
const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
function verify(P, g) {
  const { W, H, rows, cols } = P;
  for (let y = 0; y < H; y++) if (!same(clueOf(g.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(g[y * W + x]);
    if (!same(clueOf(col), cols[x])) return false;
  }
  return true;
}

// Line solving to a fixed point. Returns 1 solved, 0 stuck, -1 contradiction.
function propagate(P, g) {
  const { W, H, rows, cols } = P;
  const rD = new Uint8Array(H).fill(1), cD = new Uint8Array(W).fill(1);
  const rb = new Int8Array(W), ro = new Int8Array(W), cb = new Int8Array(H), co = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue;
      rD[y] = 0;
      let un = 0;
      for (let x = 0; x < W; x++) { rb[x] = g[y * W + x]; if (rb[x] === 0) un++; }
      if (!un) continue;
      if (++WORK > WORK_CAP) return 0;
      if (!solveLine(rb, rows[y], ro)) return -1;
      for (let x = 0; x < W; x++) if (ro[x] !== rb[x]) { g[y * W + x] = ro[x]; cD[x] = 1; more = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let un = 0;
      for (let y = 0; y < H; y++) { cb[y] = g[y * W + x]; if (cb[y] === 0) un++; }
      if (!un) continue;
      if (++WORK > WORK_CAP) return 0;
      if (!solveLine(cb, cols[x], co)) return -1;
      for (let y = 0; y < H; y++) if (co[y] !== cb[y]) { g[y * W + x] = co[y]; rD[y] = 1; more = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === 0) return 0;
  return verify(P, g) ? 1 : -1;
}

// Weighted line marginals with the cavity correction: the message from this line's
// factor to cell c excludes the incoming belief about c itself. Returns per-cell
// log-odds of the factor's message.
function lineMarg(n, clue, q) {
  const k = clue.length;
  const lq = new Float64Array(n), le = new Float64Array(n);
  for (let i = 0; i < n; i++) { lq[i] = Math.log(q[i]); le[i] = Math.log(1 - q[i]); }
  const PLq = new Float64Array(n + 1), PLe = new Float64Array(n + 1);
  for (let i = 0; i < n; i++) { PLq[i + 1] = PLq[i] + lq[i]; PLe[i + 1] = PLe[i] + le[i]; }
  const bw = (s, e) => PLq[e] - PLq[s];
  const F = new Float64Array((k + 1) * (n + 1)).fill(NEG);
  F[0] = 0;
  for (let i = 1; i <= n; i++) F[i] = F[i - 1] + le[i - 1];
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = F[j * (n + 1) + i - 1] + le[i - 1];
      const s = i - len;
      if (s >= 0) {
        const left = j === 1 ? F[s] : (s >= 1 ? F[(j - 1) * (n + 1) + s - 1] + le[s - 1] : NEG);
        if (left !== NEG) v = lse(v, left + bw(s, i));
      }
      F[j * (n + 1) + i] = v;
    }
  }
  const Z = F[k * (n + 1) + n];
  if (Z === NEG || !isFinite(Z)) return null;
  const B = new Float64Array((k + 1) * (n + 1)).fill(NEG);
  for (let i = 0; i <= n; i++) B[k * (n + 1) + i] = PLe[n] - PLe[i];
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = B[j * (n + 1) + i + 1] + le[i];
      const e = i + len;
      if (e <= n) {
        const right = j === k - 1 ? B[k * (n + 1) + e] : (e < n ? B[(j + 1) * (n + 1) + e + 1] + le[e] : NEG);
        if (right !== NEG) v = lse(v, right + bw(i, e));
      }
      B[j * (n + 1) + i] = v;
    }
  }
  const m = new Float64Array(n);
  for (let c = 0; c < n; c++) {
    let lf = NEG;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = Math.max(0, c - len + 1); s <= c && s + len <= n; s++) {
        const e = s + len;
        const left = j === 0 ? F[s] : (s >= 1 ? F[j * (n + 1) + s - 1] + le[s - 1] : NEG);
        if (left === NEG) continue;
        const right = j === k - 1 ? B[k * (n + 1) + e] : (e < n ? B[(j + 1) * (n + 1) + e + 1] + le[e] : NEG);
        if (right === NEG) continue;
        lf = lse(lf, left + (bw(s, e) - lq[c]) + right);
      }
    }
    let lz = NEG;
    for (let j = 0; j <= k; j++) {
      const a = F[j * (n + 1) + c], b = B[j * (n + 1) + c + 1];
      if (a !== NEG && b !== NEG) lz = lse(lz, a + b);
    }
    m[c] = lf - lz;
  }
  return m;
}

const EPS = 1e-9;
const sig = (lo) => 1 / (1 + Math.exp(-Math.max(-30, Math.min(30, lo))));
const logit = (q) => Math.log(q / (1 - q));

// Loopy belief propagation: row/column factor messages per cell; combined belief.
function bp(P, g, maxIter = 40) {
  const { W, H, rows, cols } = P;
  const N = W * H;
  const qr = new Float64Array(N).fill(0.5), qc = new Float64Array(N).fill(0.5);
  for (let i = 0; i < N; i++) {
    if (g[i] === 1) { qr[i] = 1 - EPS; qc[i] = 1 - EPS; }
    else if (g[i] === 2) { qr[i] = EPS; qc[i] = EPS; }
  }
  const qIn = new Float64Array(Math.max(W, H));
  for (let it = 0; it < maxIter; it++) {
    let maxDelta = 0;
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) qIn[x] = qc[y * W + x];
      const m = lineMarg(W, rows[y], qIn);
      if (!m) continue;
      for (let x = 0; x < W; x++) {
        if (g[y * W + x] !== 0) continue;
        const lo = 0.5 * logit(qr[y * W + x]) + 0.5 * m[x];
        const d = Math.abs(lo - logit(qr[y * W + x]));
        if (d > maxDelta) maxDelta = d;
        qr[y * W + x] = sig(lo);
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) qIn[y] = qr[y * W + x];
      const m = lineMarg(H, cols[x], qIn);
      if (!m) continue;
      for (let y = 0; y < H; y++) {
        if (g[y * W + x] !== 0) continue;
        const lo = 0.5 * logit(qc[y * W + x]) + 0.5 * m[y];
        const d = Math.abs(lo - logit(qc[y * W + x]));
        if (d > maxDelta) maxDelta = d;
        qc[y * W + x] = sig(lo);
      }
    }
    if (maxDelta < 0.01) break;
  }
  const b = new Float64Array(N);
  for (let i = 0; i < N; i++) {
    if (g[i] === 1) b[i] = 1;
    else if (g[i] === 2) b[i] = 0;
    else b[i] = sig(logit(qr[i]) + logit(qc[i]));
  }
  return b;
}

// Depth-first search, branching on the unknown cell with the most extreme static
// BP belief, most likely value first. Returns a solved grid or null.
function dfs(P, g, b) {
  if (++NODES > NODE_CAP) return null;
  const st = propagate(P, g);
  if (st === 1) return g;
  if (st === -1 || WORK > WORK_CAP) return null;
  let cell = -1, best = -1;
  for (let i = 0; i < g.length; i++) {
    if (g[i] !== 0) continue;
    const conf = Math.abs(b[i] - 0.5);
    if (conf > best) { best = conf; cell = i; }
  }
  if (cell < 0) return null;
  const order = b[cell] >= 0.5 ? [1, 2] : [2, 1];
  for (const v of order) {
    const g2 = g.slice();
    g2[cell] = v;
    const r = dfs(P, g2, b);
    if (r) return r;
    if (NODES > NODE_CAP || WORK > WORK_CAP) return null;
  }
  return null;
}

function solvePuzzle(P) {
  WORK = 0; NODES = 0;
  const g = new Int8Array(P.W * P.H);
  const st = propagate(P, g);
  if (st === 1) return g;
  if (st === -1) return g;
  const fallback = g.slice();
  const b = bp(P, g);
  const r = dfs(P, g, b);
  return r ?? fallback;
}

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return { W: width, H: height, rows: lines.slice(1, 1 + height).map(clue), cols: lines.slice(1 + height, 1 + height + width).map(clue) };
}

for (const id of readdirSync(I).sort()) {
  const P = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const g = solvePuzzle(P);
  const out = [];
  for (let y = 0; y < P.H; y++) {
    let s = '';
    for (let x = 0; x < P.W; x++) s += g[y * P.W + x] === 1 ? '#' : '.';
    out.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
