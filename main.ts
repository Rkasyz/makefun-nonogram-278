// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Written from scratch: an exact DP line solver, constraint propagation to a
// fixed point, probing (try each unknown cell both ways), and depth-first
// search that branches on the whole placements of the line with the fewest
// placements (falling back to a single balanced cell when a line has many).
//
// Node 22, standard library only. Deterministic: every budget is counted in
// work units (roughly one DP cell of a line solve), never the wall clock, so
// two executions of one run write the same bytes. One wall budget is shared
// across the set's 10 instances, split in proportion to each instance's size,
// with unused budget rolling over to the later instances. An instance whose
// search runs out of budget still gets a format-valid best-effort grid.

import { chmodSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Deterministic work budgets, in units of roughly one DP cell of a line solve.
const TOTAL_WORK = 980_000_000;
const MAX_DEPTH = 1000;
const PROBE_FRACTION = 0.7; // share of an instance's budget probing may use:
// probing is the engine that cracks the medium puzzles (it did ~all the work
// on practice i005), and it exits after one pass when it moves nothing, so a
// large allowance is cheap on puzzles it cannot help.
const COUNT_CAP = 8; // placement counts are capped here (a branching heuristic only)
const MAX_LINE_PLACEMENTS = 4; // branch on whole-line placements when a line has this few
const MAX_PROBE_PASSES = 10;

// Per-instance work cap by size tier. Small puzzles need <1M work on practice
// but get headroom for a harder scored draw; medium puzzles (40-50 a side)
// are the expensive-but-solvable ones; big puzzles (60-70) are near
// unconstrained after line solving (a branch determines ~1.5 cells), so they
// get a bounded attempt and cannot starve the earlier instances.
function tierCap(cells) {
  if (cells <= 900) return 40_000_000;
  if (cells <= 2500) return 250_000_000;
  return 80_000_000;
}

/** Parse puzzle.txt: "W H", then H row clues, then W column clues ("0" = empty). */
function parsePuzzle(text) {
  const lines = text.split('\n').map((l) => l.trim()).filter((l) => l.length > 0);
  const [width, height] = lines[0].split(/\s+/).map(Number);
  const clue = (l) => (l === '0' ? [] : l.split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

/** Whether a fully known grid satisfies every clue. */
function lineMatches(grid, start, step, len, clue) {
  let bi = 0;
  let run = 0;
  for (let i = 0; i < len; i++) {
    if (grid[start + i * step] === FILLED) run++;
    else if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= clue.length || clue[bi] !== run) return false;
    bi++;
  }
  return bi === clue.length;
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  for (let y = 0; y < H; y++) if (!lineMatches(grid, y * W, 1, W, rows[y])) return false;
  for (let x = 0; x < W; x++) if (!lineMatches(grid, x, W, H, cols[x])) return false;
  return true;
}

/**
 * Exact line solving by forward/backward dynamic programming over the block
 * placements, plus capped placement counting and placement enumeration for
 * branching. Scratch buffers are reused across calls.
 */
class LineSolver {
  constructor(maxL, maxK) {
    this.maxL = maxL;
    this.maxK = maxK;
    this.S1 = maxL + 1;
    this.S2 = maxL + 2;
    this.fwd = new Uint8Array((maxK + 1) * this.S1);
    this.bwd = new Uint8Array((maxK + 1) * this.S2);
    this.cntF = new Int32Array((maxK + 1) * this.S1);
    this.cntB = new Int32Array((maxK + 1) * this.S2);
    this.eb = new Int32Array(maxL + 1);
    this.fb = new Int32Array(maxL + 1);
    this.canEmpty = new Uint8Array(maxL);
    this.mark = new Int32Array(maxL + 1);
    this.fill = new Int32Array(maxL);
  }

  prefix(line) {
    const L = line.length;
    const eb = this.eb;
    const fb = this.fb;
    eb[0] = 0;
    fb[0] = 0;
    for (let i = 0; i < L; i++) {
      eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
      fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
    }
  }

  /**
   * Solve one line exactly: write into `out` every cell all placements
   * consistent with `line` and `clue` agree on. Returns false when no
   * placement fits (a contradiction).
   */
  solve(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    const S1 = this.S1;
    const S2 = this.S2;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const eb = this.eb;
    const fb = this.fb;
    this.prefix(line);
    // fwd[j*S1+i]: blocks 0..j-1 fit in cells [0,i).
    for (let i = 0; i <= L; i++) fwd[i] = fb[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * S1;
      const prev = (j - 1) * S1;
      fwd[base] = 0;
      for (let i = 1; i <= L; i++) {
        let ok = 0;
        if (line[i - 1] !== FILLED && fwd[base + i - 1]) ok = 1;
        if (!ok) {
          const s = i - len;
          if (s >= 0 && eb[i] - eb[s] === 0) {
            if (j === 1) {
              if (fwd[s]) ok = 1;
            } else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1]) ok = 1;
          }
        }
        fwd[base + i] = ok;
      }
    }
    if (!fwd[k * S1 + L]) return false;
    // bwd[j*S2+i]: blocks j..k-1 fit in cells [i,L).
    const bLast = k * S2;
    for (let i = 0; i <= L; i++) bwd[bLast + i] = fb[L] - fb[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * S2;
      const next = (j + 1) * S2;
      bwd[base + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let ok = 0;
        if (line[i] !== FILLED && bwd[base + i + 1]) ok = 1;
        if (!ok) {
          const e = i + len;
          if (e <= L && eb[e] - eb[i] === 0) {
            if (j === k - 1) {
              if (bwd[bLast + e]) ok = 1;
            } else if (e < L && line[e] !== FILLED && bwd[next + e + 1]) ok = 1;
          }
        }
        bwd[base + i] = ok;
      }
    }
    // A cell may be empty when some split of the blocks leaves it out.
    const canEmpty = this.canEmpty;
    for (let c = 0; c < L; c++) canEmpty[c] = 0;
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * S1 + c] && bwd[j * S2 + c + 1]) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    // Mark every cell some block of some placement covers.
    const mark = this.mark;
    for (let i = 0; i <= L; i++) mark[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (eb[s + len] - eb[s] !== 0) continue;
        let left;
        if (j === 0) left = fwd[s] === 1;
        else left = s >= 1 && line[s - 1] !== FILLED && fwd[j * S1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        let right;
        if (j === k - 1) right = bwd[bLast + e] === 1;
        else right = e < L && line[e] !== FILLED && bwd[(j + 1) * S2 + e + 1] === 1;
        if (!right) continue;
        mark[s]++;
        mark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += mark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  /**
   * Count the placements consistent with `line` and `clue`, capped at `cap`
   * (exact below the cap). Fills this.fill[c] with the capped number of
   * placements that fill cell c. Returns the capped total (0 = contradiction).
   */
  count(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    const S1 = this.S1;
    const S2 = this.S2;
    const cntF = this.cntF;
    const cntB = this.cntB;
    const eb = this.eb;
    const fb = this.fb;
    const fill = this.fill;
    this.prefix(line);
    for (let i = 0; i <= L; i++) cntF[i] = fb[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * S1;
      const prev = (j - 1) * S1;
      cntF[base] = 0;
      for (let i = 1; i <= L; i++) {
        let v = 0;
        if (line[i - 1] !== FILLED) v = cntF[base + i - 1];
        const s = i - len;
        if (s >= 0 && eb[i] - eb[s] === 0) {
          if (j === 1) v += cntF[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += cntF[prev + s - 1];
        }
        cntF[base + i] = v > cap ? cap : v;
      }
    }
    const total = cntF[k * S1 + L];
    if (total === 0) return 0;
    const bLast = k * S2;
    for (let i = 0; i <= L; i++) cntB[bLast + i] = fb[L] - fb[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * S2;
      const next = (j + 1) * S2;
      cntB[base + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let v = 0;
        if (line[i] !== FILLED) v = cntB[base + i + 1];
        const e = i + len;
        if (e <= L && eb[e] - eb[i] === 0) {
          if (j === k - 1) v += cntB[bLast + e];
          else if (e < L && line[e] !== FILLED) v += cntB[next + e + 1];
        }
        cntB[base + i] = v > cap ? cap : v;
      }
    }
    for (let c = 0; c < L; c++) fill[c] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (eb[s + len] - eb[s] !== 0) continue;
        let left;
        if (j === 0) left = cntF[s];
        else left = s >= 1 && line[s - 1] !== FILLED ? cntF[j * S1 + s - 1] : 0;
        if (!left) continue;
        const e = s + len;
        let right;
        if (j === k - 1) right = cntB[bLast + e];
        else right = e < L && line[e] !== FILLED ? cntB[(j + 1) * S2 + e + 1] : 0;
        if (!right) continue;
        let prod = left * right;
        if (prod > cap) prod = cap;
        for (let c = s; c < e; c++) {
          const v = fill[c] + prod;
          fill[c] = v > cap ? cap : v;
        }
      }
    }
    return total;
  }

  /**
   * Enumerate up to `maxN` placements of `clue` consistent with `line`, as
   * full line patterns (FILLED in the blocks, EMPTY elsewhere), in
   * deterministic order.
   */
  enumerate(line, clue, maxN) {
    const L = line.length;
    const k = clue.length;
    const out = [];
    const pat = new Int8Array(L).fill(EMPTY);
    const place = (j, pos) => {
      if (out.length >= maxN) return;
      if (j > 0 && line[pos - 1] === FILLED) return; // mandatory gap cell filled
      if (j === k) {
        for (let c = pos; c < L; c++) if (line[c] === FILLED) return;
        out.push(pat.slice());
        return;
      }
      const len = clue[j];
      let rem = 0;
      for (let t = j + 1; t < k; t++) rem += clue[t] + 1;
      const maxS = L - len - rem;
      for (let s = pos; s <= maxS; s++) {
        let bad = false;
        for (let c = pos; c < s; c++) {
          if (line[c] === FILLED) {
            bad = true;
            break;
          }
        }
        if (bad) break; // a wider gap keeps the same filled cell
        for (let c = s; c < s + len; c++) {
          if (line[c] === EMPTY) {
            bad = true;
            break;
          }
        }
        if (bad) continue; // a later start may clear the empty cell
        for (let c = s; c < s + len; c++) pat[c] = FILLED;
        place(j + 1, s + len + 1);
        for (let c = s; c < s + len; c++) pat[c] = EMPTY;
        if (out.length >= maxN) return;
      }
    };
    place(0, 0);
    return out;
  }
}

/**
 * Line solving to a fixed point. `initRows`/`initCols` (optional dirty sets)
 * limit the first pass to those lines; without them every line starts dirty.
 * Returns 'solved', 'stuck' or 'contradiction'; 'stuck' also covers running
 * out of work budget. The grid is only ever changed to forced values.
 */
function propagate(puzzle, grid, ls, work, initRows, initCols) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowDirty = initRows ? initRows.slice() : new Uint8Array(H).fill(1);
  const colDirty = initCols ? initCols.slice() : new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        const v = grid[y * W + x];
        rowBuf[x] = v;
        if (v === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (work.used >= work.limit) return 'stuck';
      work.used += 3 * W * (rows[y].length + 1);
      if (!ls.solve(rowBuf, rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        const v = grid[y * W + x];
        colBuf[y] = v;
        if (v === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (work.used >= work.limit) return 'stuck';
      work.used += 3 * H * (cols[x].length + 1);
      if (!ls.solve(colBuf, cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

/**
 * Probing: every unknown cell is tried filled and empty (each trial is a
 * propagation from that cell's row and column only). A value that
 * contradicts is ruled out; cells both trials agree on are set. Runs within
 * `allowance` work units; everything it sets is forced, so a stopped probe
 * is still sound.
 */
function probe(puzzle, grid, ls, work, allowance) {
  const { width: W, height: H } = puzzle;
  const probeEnd = Math.min(work.limit, work.used + allowance);
  const savedLimit = work.limit;
  work.limit = probeEnd;
  for (let pass = 0; pass < MAX_PROBE_PASSES; pass++) {
    let moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (work.used >= probeEnd) {
        work.limit = savedLimit;
        return 'stuck';
      }
      const y = (cell / W) | 0;
      const x = cell % W;
      const dr = new Uint8Array(H);
      dr[y] = 1;
      const dc = new Uint8Array(W);
      dc[x] = 1;
      const gA = grid.slice();
      gA[cell] = FILLED;
      const sA = propagate(puzzle, gA, ls, work, dr, dc);
      if (sA === 'solved') {
        grid.set(gA);
        work.limit = savedLimit;
        return 'solved';
      }
      const gB = grid.slice();
      gB[cell] = EMPTY;
      const sB = propagate(puzzle, gB, ls, work, dr, dc);
      if (sB === 'solved') {
        grid.set(gB);
        work.limit = savedLimit;
        return 'solved';
      }
      if (sA === 'contradiction' && sB === 'contradiction') {
        work.limit = savedLimit;
        return 'contradiction';
      }
      if (sA === 'contradiction') {
        grid.set(gB);
        moved = true;
      } else if (sB === 'contradiction') {
        grid.set(gA);
        moved = true;
      } else {
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && gA[i] !== UNKNOWN && gA[i] === gB[i]) {
            grid[i] = gA[i];
            changed = true;
          }
        }
        if (changed) moved = true;
      }
    }
    if (!moved) break;
    const s = propagate(puzzle, grid, ls, work);
    if (s !== 'stuck') {
      work.limit = savedLimit;
      return s;
    }
    if (work.used >= probeEnd) break;
  }
  work.limit = savedLimit;
  return 'stuck';
}

/** Pick the branch: the line (row or column) with the fewest placements. */
function chooseBranch(puzzle, grid, ls, work) {
  const { width: W, height: H, rows, cols } = puzzle;
  let best = null;
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  for (let y = 0; y < H; y++) {
    let unk = 0;
    for (let x = 0; x < W; x++) {
      const v = grid[y * W + x];
      rowBuf[x] = v;
      if (v === UNKNOWN) unk++;
    }
    if (unk === 0) continue;
    if (work.used >= work.limit) return null;
    work.used += 2 * W * (rows[y].length + 1);
    const total = ls.count(rowBuf, rows[y], COUNT_CAP);
    if (total === 0) return { kind: 'contradiction' };
    if (!best || total < best.total) best = { total, isRow: true, index: y };
    if (best.total === 2) break; // cannot do better than two placements
  }
  if (!best || best.total > 2) {
    for (let x = 0; x < W; x++) {
      let unk = 0;
      for (let y = 0; y < H; y++) {
        const v = grid[y * W + x];
        colBuf[y] = v;
        if (v === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (work.used >= work.limit) return null;
      work.used += 2 * H * (cols[x].length + 1);
      const total = ls.count(colBuf, cols[x], COUNT_CAP);
      if (total === 0) return { kind: 'contradiction' };
      if (!best || total < best.total) best = { total, isRow: false, index: x };
      if (best.total === 2) break;
    }
  }
  if (!best) return null;
  const L = best.isRow ? W : H;
  const clue = best.isRow ? rows[best.index] : cols[best.index];
  const line = new Int8Array(L);
  if (best.isRow) {
    for (let x = 0; x < W; x++) line[x] = grid[best.index * W + x];
  } else {
    for (let y = 0; y < H; y++) line[y] = grid[y * W + best.index];
  }
  const total = ls.count(line, clue, COUNT_CAP);
  if (total === 0) return { kind: 'contradiction' };
  if (total <= MAX_LINE_PLACEMENTS) {
    const placements = ls.enumerate(line, clue, MAX_LINE_PLACEMENTS);
    if (placements.length === 0) return { kind: 'contradiction' };
    return { kind: 'line', isRow: best.isRow, index: best.index, placements };
  }
  // Single cell: the unknown cell of this line whose fill count is closest
  // to half the placements (the most balanced split).
  let cell = -1;
  let cellPos = -1;
  let bestDiff = Infinity;
  for (let c = 0; c < L; c++) {
    if (line[c] !== UNKNOWN) continue;
    const diff = Math.abs(2 * ls.fill[c] - total);
    if (diff < bestDiff) {
      bestDiff = diff;
      cellPos = c;
    }
  }
  if (cellPos < 0) return null;
  cell = best.isRow ? best.index * W + cellPos : cellPos * W + best.index;
  return { kind: 'cell', cell };
}

function applyLine(grid, puzzle, branch, pat) {
  const { width: W, height: H } = puzzle;
  if (branch.isRow) {
    for (let x = 0; x < W; x++) grid[branch.index * W + x] = pat[x];
  } else {
    for (let y = 0; y < H; y++) grid[y * W + branch.index] = pat[y];
  }
}

/** Depth-first search with propagation (and probing at the root). */
function dfs(puzzle, grid, depth, ls, work, probeAllowance) {
  const r = propagate(puzzle, grid, ls, work);
  if (r !== 'stuck') return r;
  if (work.used >= work.limit || depth >= MAX_DEPTH) return 'stuck';
  if (depth === 0) {
    const pr = probe(puzzle, grid, ls, work, probeAllowance);
    if (pr !== 'stuck') return pr;
    if (work.used >= work.limit) return 'stuck';
  }
  const branch = chooseBranch(puzzle, grid, ls, work);
  if (!branch) return 'stuck';
  if (branch.kind === 'contradiction') return 'contradiction';
  if (branch.kind === 'line') {
    for (const pat of branch.placements) {
      const g2 = grid.slice();
      applyLine(g2, puzzle, branch, pat);
      const s = dfs(puzzle, g2, depth + 1, ls, work, 0);
      if (s === 'solved') {
        grid.set(g2);
        return 'solved';
      }
      if (work.used >= work.limit) return 'stuck';
    }
    return 'contradiction';
  }
  for (const v of [FILLED, EMPTY]) {
    const g2 = grid.slice();
    g2[branch.cell] = v;
    const s = dfs(puzzle, g2, depth + 1, ls, work, 0);
    if (s === 'solved') {
      grid.set(g2);
      return 'solved';
    }
    if (work.used >= work.limit) return 'stuck';
  }
  return 'contradiction';
}

function solveInstance(puzzle, ls, work) {
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const probeAllowance = Math.floor(work.limit * PROBE_FRACTION);
  const status = dfs(puzzle, grid, 0, ls, work, probeAllowance);
  return { grid, status };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(I).sort();
const puzzles = [];
for (const id of ids) {
  let text;
  try {
    text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  } catch {
    continue;
  }
  puzzles.push({ id, puzzle: parsePuzzle(text) });
}

let remainingWork = TOTAL_WORK;
const caps = puzzles.map((p) => tierCap(p.puzzle.width * p.puzzle.height));
for (let pi = 0; pi < puzzles.length; pi++) {
  const { id, puzzle } = puzzles[pi];
  // An instance may use its tier cap, or more when earlier instances left
  // budget over, but never at the expense of the reserve the later instances
  // still need for their own tier caps.
  let reserveAfter = 0;
  for (let pj = pi + 1; pj < puzzles.length; pj++) reserveAfter += caps[pj];
  let cap = caps[pi];
  if (remainingWork - reserveAfter > cap) cap = remainingWork - reserveAfter;
  if (cap > remainingWork) cap = remainingWork;
  if (cap < 0) cap = 0;
  const work = { used: 0, limit: cap };
  const maxL = Math.max(puzzle.width, puzzle.height);
  let maxK = 0;
  for (const c of puzzle.rows) maxK = Math.max(maxK, c.length);
  for (const c of puzzle.cols) maxK = Math.max(maxK, c.length);
  const ls = new LineSolver(maxL, maxK);
  let grid = new Int8Array(puzzle.width * puzzle.height);
  try {
    grid = solveInstance(puzzle, ls, work).grid;
  } catch {
    // Never let one instance abort the run: an all-empty grid is still a
    // format-valid answer for this instance.
  }
  remainingWork -= work.used;
  if (remainingWork < 0) remainingWork = 0;
  const lines = [];
  for (let y = 0; y < puzzle.height; y++) {
    let s = '';
    for (let x = 0; x < puzzle.width; x++) s += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  const outPath = join(O, id, 'solution.txt');
  writeFileSync(outPath, lines.join('\n') + '\n');
  chmodSync(outPath, 0o644); // explicit: umask must not leave a 0600 file behind
}
