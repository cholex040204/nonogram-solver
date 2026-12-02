// Nonogram solver — my own implementation.
// Exact line solving by forward/backward DP, full probing, and depth-first search
// over the most constrained line. Deterministic: every budget is counted in work
// units (line solves), never wall time. No clock, no randomness, no environment
// reads except /input and /output. Node 22 runs this file as main.ts.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;
const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---- deterministic work budget (line solves) ----
let WORK = 0;
let WORK_LIMIT = 0;
const DEBUG = !!process.env.MAKEFUN_DEBUG;
let NODES = 0;
let TRIALS = 0;

// ---- scratch (solveLine is never re-entered, so reuse is safe) ----
const MAXL = 256;
const _ePref = new Int32Array(MAXL + 1);
const _fPref = new Int32Array(MAXL + 1);
const _canE = new Uint8Array(MAXL);
const _fillMark = new Int32Array(MAXL + 1);
let _fwd = new Uint8Array(0);
let _bwd = new Uint8Array(0);
function ensureScratch(L, k) {
  const needF = (k + 1) * (L + 1);
  const needB = (k + 1) * (L + 2);
  if (_fwd.length < needF) _fwd = new Uint8Array(needF);
  if (_bwd.length < needB) _bwd = new Uint8Array(needB);
}

// ---- parsing ----
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (s) => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < H; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < W; x++) cols.push(clue(lines[1 + H + x]));
  return { W, H, rows, cols };
}

// ---- exact line solve ----
// line: Int8Array-like of U/F/E, clue: block lengths. Writes every forced cell
// into out (U where the line leaves the cell open). Returns false on contradiction.
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  ensureScratch(L, k);
  const W1 = L + 1;
  const W2 = L + 2;
  const fwd = _fwd;
  const bwd = _bwd;
  // Boundary cells the recurrences never write (the scratch is reused across
  // calls, so stale values would leak in): no block fits in zero cells, and
  // no block fits past the line's end.
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  _ePref[0] = 0;
  _fPref[0] = 0;
  for (let i = 0; i < L; i++) {
    _ePref[i + 1] = _ePref[i] + (line[i] === E ? 1 : 0);
    _fPref[i + 1] = _fPref[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => _ePref[b] - _ePref[a] === 0;
  const noF = (a, b) => _fPref[b] - _fPref[a] === 0;
  // fwd[j][i]: blocks 0..j-1 fit inside line[0..i).
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (fwd[base + i - 1] && line[i - 1] !== F) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && noE(s, i)) {
          if (j === 1) ok = fwd[s];
          else if (s >= 1 && line[s - 1] !== F && fwd[prev + s - 1]) ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (!fwd[k * W1 + L]) return false;
  // bwd[j][i]: blocks j..k-1 fit inside line[i..L).
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== F && bwd[base + i + 1]) ok = 1;
      else {
        const e = i + len;
        if (e <= L && noE(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e];
          else if (e < L && line[e] !== F && bwd[next + e + 1]) ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }
  // A cell can be empty when some split of the blocks leaves it out.
  for (let c = 0; c < L; c++) {
    if (line[c] === F) { _canE[c] = 0; continue; }
    let ce = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] && bwd[j * W2 + c + 1]) { ce = 1; break; }
    }
    _canE[c] = ce;
  }
  // A cell must be filled when every placement of some block covers it.
  _fillMark.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? fwd[s] : (s >= 1 && line[s - 1] !== F && fwd[j * W1 + s - 1]);
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] : (e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1]);
      if (!right) continue;
      _fillMark[s]++;
      _fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += _fillMark[c];
    if (line[c] === F) { out[c] = F; continue; }
    const f = run > 0;
    const e = _canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? U : f ? F : E;
  }
  return true;
}

// ---- grid helpers ----
function lineClueOf(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === F) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}
function verify(p, grid) {
  const { W, H, rows, cols } = p;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClueOf(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  const col = new Int8Array(H);
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClueOf(col), cols[x])) return false;
  }
  return true;
}

// Reusable line buffers (propagation is sequential, so sharing is safe).
const _rowBuf = new Int8Array(MAXL);
const _rowOut = new Int8Array(MAXL);
const _colBuf = new Int8Array(MAXL);
const _colOut = new Int8Array(MAXL);

// Line solving to a fixed point on grid (changed in place).
// rowDirty/colDirty mark the lines to (re)solve; null means all of them.
// Returns 'solved' | 'stuck' | 'contradiction' | 'out' (work budget spent).
function propagate(p, grid, rowDirty, colDirty) {
  const { W, H, rows, cols } = p;
  const rd = rowDirty ?? new Uint8Array(H).fill(1);
  const cd = colDirty ?? new Uint8Array(W).fill(1);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rd[y]) continue;
      rd[y] = 0;
      for (let x = 0; x < W; x++) _rowBuf[x] = grid[y * W + x];
      if (++WORK > WORK_LIMIT) return 'out';
      if (!solveLine(_rowBuf.subarray(0, W), rows[y], _rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (_rowOut[x] !== _rowBuf[x]) { grid[y * W + x] = _rowOut[x]; cd[x] = 1; more = true; }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!cd[x]) continue;
      cd[x] = 0;
      for (let y = 0; y < H; y++) _colBuf[y] = grid[y * W + x];
      if (++WORK > WORK_LIMIT) return 'out';
      if (!solveLine(_colBuf.subarray(0, H), cols[x], _colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (_colOut[y] !== _colBuf[y]) { grid[y * W + x] = _colOut[y]; rd[y] = 1; more = true; }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
  return verify(p, grid) ? 'solved' : 'contradiction';
}

// ---- placement enumeration (for choosing the branch line) ----
const _starts = new Int32Array(128);
function enumPlacements(line, clue, cap, fill) {
  const L = line.length;
  const k = clue.length;
  fill.fill(0, 0, L);
  let count = 0;
  function rec(j, pos) {
    if (count >= cap) return;
    if (j === k) {
      const from = pos > 0 ? pos - 1 : 0;
      for (let i = from; i < L; i++) if (line[i] === F) return;
      count++;
      for (let b = 0; b < k; b++) {
        const s = _starts[b];
        const len = clue[b];
        for (let c = s; c < s + len; c++) fill[c]++;
      }
      return;
    }
    if (j > 0 && line[pos - 1] === F) return;
    const len = clue[j];
    let rem = 0;
    for (let t = j + 1; t < k; t++) rem += clue[t] + 1;
    for (let s = pos; s + len + rem <= L; s++) {
      if (count >= cap) return;
      let ok = true;
      for (let i = pos; i < s; i++) if (line[i] === F) { ok = false; break; }
      if (!ok) break;
      for (let i = s; i < s + len; i++) if (line[i] === E) { ok = false; break; }
      if (!ok) continue;
      _starts[j] = s;
      rec(j + 1, s + len + 1);
    }
  }
  rec(0, 0);
  return count;
}

const _lineBuf = new Int8Array(MAXL);
const _fillCount = new Int32Array(MAXL);

// Pick the branch cell: the line with the fewest consistent placements
// (among the lines with the fewest unknown cells), then within it the unknown
// cell whose placements disagree most evenly. Returns {cell, first, second}.
function chooseBranch(p, grid) {
  const { W, H, rows, cols } = p;
  const cands = [];
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0) cands.push({ kind: 0, idx: y, n, first });
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0) cands.push({ kind: 1, idx: x, n, first });
  }
  if (cands.length === 0) return null;
  cands.sort((a, b) => a.n - b.n);
  const short = cands.slice(0, 6);
  let best = null;
  for (const c of short) {
    const L = c.kind === 0 ? W : H;
    const clue = c.kind === 0 ? rows[c.idx] : cols[c.idx];
    if (c.kind === 0) {
      for (let x = 0; x < W; x++) _lineBuf[x] = grid[c.idx * W + x];
    } else {
      for (let y = 0; y < H; y++) _lineBuf[y] = grid[y * W + c.idx];
    }
    const total = enumPlacements(_lineBuf.subarray(0, L), clue, 64, _fillCount);
    if (total === 0) continue; // cannot happen after propagation; ignore
    if (!best || total < best.total || (total === best.total && c.n < best.n)) {
      best = { total, n: c.n, kind: c.kind, idx: c.idx, fills: _fillCount.slice(0, L) };
    }
  }
  if (!best) return { cell: cands[0].first, first: F, second: E };
  const L = best.kind === 0 ? W : H;
  let cell = -1;
  let first = F;
  let bestBal = -1;
  for (let i = 0; i < L; i++) {
    const pos = best.kind === 0 ? best.idx * W + i : i * W + best.idx;
    if (grid[pos] !== U) continue;
    const f = best.fills[i];
    const bal = Math.min(f, best.total - f);
    if (bal > bestBal) {
      bestBal = bal;
      cell = pos;
      first = f * 2 >= best.total ? F : E;
    }
  }
  if (cell < 0) return { cell: cands[0].first, first: F, second: E };
  return { cell, first, second: first === F ? E : F };
}

// ---- probing ----
// Try every unknown cell both ways (with propagation from just its row and
// column dirty): a value that contradicts is ruled out, and cells both trials
// agree on are set. Returns 'solved' | 'contradiction' | 'stuck' | 'changed' | 'out'.
function probe(p, grid) {
  const { W, H } = p;
  let changedAny = false;
  for (let cell = 0; cell < grid.length; cell++) {
    if (grid[cell] !== U) continue;
    if (WORK > WORK_LIMIT) return 'out';
    TRIALS++;
    const y = (cell / W) | 0;
    const x = cell % W;
    const gF = grid.slice();
    gF[cell] = F;
    const dRF = new Uint8Array(H);
    const dCF = new Uint8Array(W);
    dRF[y] = 1;
    dCF[x] = 1;
    const sF = propagate(p, gF, dRF, dCF);
    if (sF === 'solved') { grid.set(gF); return 'solved'; }
    if (sF === 'out') return 'out';
    const gE = grid.slice();
    gE[cell] = E;
    const dRE = new Uint8Array(H);
    const dCE = new Uint8Array(W);
    dRE[y] = 1;
    dCE[x] = 1;
    const sE = propagate(p, gE, dRE, dCE);
    if (sE === 'solved') { grid.set(gE); return 'solved'; }
    if (sE === 'out') return 'out';
    if (sF === 'contradiction' && sE === 'contradiction') return 'contradiction';
    if (sF === 'contradiction') { grid[cell] = E; changedAny = true; continue; }
    if (sE === 'contradiction') { grid[cell] = F; changedAny = true; continue; }
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === U && gF[i] !== U && gF[i] === gE[i]) { grid[i] = gF[i]; changedAny = true; }
    }
  }
  return changedAny ? 'changed' : 'stuck';
}

// ---- depth-first search ----
const PROBE_DEPTH = 1; // full probing at the root and one level down
function dfs(p, grid, depth) {
  NODES++;
  for (;;) {
    const st = propagate(p, grid, null, null);
    if (st !== 'stuck') return st;
    if (depth > PROBE_DEPTH) break;
    const pr = probe(p, grid);
    if (pr === 'changed') continue; // probe set cells: propagate again
    if (pr === 'stuck') break; // probing found nothing: go branch
    return pr; // solved, contradiction, or out
  }
  const br = chooseBranch(p, grid);
  if (!br) return 'contradiction';
  const g2 = grid.slice();
  g2[br.cell] = br.first;
  let r = dfs(p, g2, depth + 1);
  if (r === 'solved') { grid.set(g2); return 'solved'; }
  if (r === 'out') return 'out';
  const g3 = grid.slice();
  g3[br.cell] = br.second;
  r = dfs(p, g3, depth + 1);
  if (r === 'solved') { grid.set(g3); return 'solved'; }
  return r;
}

// ---- driver ----
const ids = readdirSync(INPUT).sort();
const puzzles = ids.map((id) => {
  const p = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  return { id, ...p };
});
// Smallest first: bank the cheap solves, spend the remaining budget on the big ones.
puzzles.sort((a, b) => (a.W * a.H - b.W * b.H) || (a.id < b.id ? -1 : 1));

// Work budgets (line solves), tuned by measurement on the practice set.
// A single puzzle never eats the whole budget; the rest rolls on.
// The whole set must finish inside 60s, and the grading sandbox is slower
// than this machine, so the total is capped to ~20s of local time; the
// 60-70 puzzles are unlikely to solve and get a bounded, even share.
const PER_PUZZLE_CAP = 150000;
let globalLeft = 750000;
for (const puz of puzzles) {
  const grid = new Int8Array(puz.W * puz.H);
  WORK = 0;
  NODES = 0;
  TRIALS = 0;
  WORK_LIMIT = Math.min(PER_PUZZLE_CAP, globalLeft);
  const res = dfs(puz, grid, 0);
  globalLeft -= WORK;
  if (DEBUG) console.error(`${puz.id} ${puz.W}x${puz.H} res=${res} work=${WORK} nodes=${NODES} trials=${TRIALS} globalLeft=${globalLeft}`);
  const rows = [];
  for (let y = 0; y < puz.H; y++) {
    let line = '';
    for (let x = 0; x < puz.W; x++) line += grid[y * puz.W + x] === F ? '#' : '.';
    rows.push(line);
  }
  mkdirSync(join(OUTPUT, puz.id), { recursive: true });
  writeFileSync(join(OUTPUT, puz.id, 'solution.txt'), rows.join('\n') + '\n');
}
