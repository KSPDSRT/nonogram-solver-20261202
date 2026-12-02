import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Grid cells: 0 unknown, 1 filled, 2 empty. Deterministic: work budgets only, no clock.
let WORK = 0;
let NODES = 0;
const WORK_CAP = 400000;
const NODE_CAP = 20000;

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

// Count (up to cap) and optionally list the placements of one line consistent with its cells.
// A placement is the list of block start positions.
function placements(ln, clue, cap, list) {
  const n = ln.length, k = clue.length;
  const eB = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) eB[i + 1] = eB[i] + (ln[i] === 2 ? 1 : 0);
  const noE = (a, b) => eB[b] - eB[a] === 0;
  const starts = [];
  let count = 0;
  const rec = (j, pos) => {
    if (count >= cap) return;
    if (j === k) {
      for (let i = pos; i < n; i++) if (ln[i] === 1) return;
      count++;
      if (list) list.push(starts.slice());
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= n; s++) {
      if (count >= cap) return;
      if (s > pos && ln[s - 1] === 1) break; // filled cell in the gap stays uncovered
      if (s + len < n && ln[s + len] === 1) continue; // separator after the block
      if (!noE(s, s + len)) continue;
      starts.push(s);
      rec(j + 1, s + len + 1);
      starts.pop();
    }
  };
  rec(0, 0);
  return count;
}

function dfs(P, g) {
  if (++NODES > NODE_CAP) return null;
  const st = propagate(P, g);
  if (st === 1) return g;
  if (st === -1 || WORK > WORK_CAP) return null;
  const { W, H, rows, cols } = P;
  // Branch on the line with the fewest placements (>1).
  let best = null, bestCount = Infinity, bestIsRow = true, bestIdx = -1;
  const rb = new Int8Array(Math.max(W, H));
  const tryLine = (isRow, idx, ln, clue) => {
    let un = 0;
    for (let i = 0; i < ln.length; i++) if (ln[i] === 0) un++;
    if (!un) return;
    const c = placements(ln, clue, Math.min(bestCount, 65), null);
    if (c > 1 && c < bestCount) { bestCount = c; bestIsRow = isRow; bestIdx = idx; best = ln.slice(); }
  };
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) rb[x] = g[y * W + x];
    tryLine(true, y, rb.subarray(0, W), rows[y]);
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) rb[y] = g[y * W + x];
    tryLine(false, x, rb.subarray(0, H), cols[x]);
  }
  if (!best) return null;
  const clue = bestIsRow ? rows[bestIdx] : cols[bestIdx];
  const list = [];
  placements(best, clue, 1000000, list);
  for (const starts of list) {
    if (WORK > WORK_CAP || NODES > NODE_CAP) return null;
    const g2 = g.slice();
    const n = best.length;
    const filled = new Uint8Array(n);
    for (let j = 0; j < clue.length; j++) for (let i = 0; i < clue[j]; i++) filled[starts[j] + i] = 1;
    if (bestIsRow) for (let x = 0; x < n; x++) g2[bestIdx * W + x] = filled[x] ? 1 : 2;
    else for (let y = 0; y < n; y++) g2[y * W + bestIdx] = filled[y] ? 1 : 2;
    const r = dfs(P, g2);
    if (r) return r;
  }
  return null;
}

function solvePuzzle(P) {
  WORK = 0; NODES = 0;
  const g = new Int8Array(P.W * P.H);
  const r = dfs(P, g);
  return r ?? g;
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
