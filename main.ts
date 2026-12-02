// Nonogram solver — entry for make.fun nonogram-solver-01-run-20261202.
//
// Approach (from our own 1 Dec 2026 research, skill
// ~/workspace/custom-skills/nonogram-solver/SKILL.md): exact DP-counting line
// solver (forward/backward feasibility tables) + dirty-queue fixpoint
// propagation + FULL probing (every unknown cell, repeated to a fixpoint) as
// the branching guide + per-cell DFS with an undo trail + a memoised line
// solver. Ideas paraphrased from the public literature (pbnsolve, Wu et al.
// 2013, Batenburg & Kosters); every line of code here is written by us for
// this entry — nothing is copied from the kit, the house baseline, or any
// public solver.
//
// Budgeting is by WORK, never by the clock: each puzzle gets 60 line solves
// per cell (a 65x69 puzzle gets ~269k). Two runs therefore write identical
// bytes. A puzzle whose budget runs out is answered with an all-empty grid
// (all '.'), so one hard puzzle can never sink the run.
//
// Node 22, standard library only, no installs, no network, no clock reads.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const WORK_PER_CELL = 60;

// ------------------------------------------------------------------ parsing
function parsePuzzle(text) {
  const lines = text.trim().split('\n').map((s) => s.trim());
  const [width, height] = lines[0].split(/\s+/).map(Number);
  const clue = (s) => (s === '0' || s === '' ? [] : s.split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

// Independent check: recompute the clues from a finished grid and compare
// them with the puzzle's own clues. Never trust the solver's internal state.
function verifyPuzzle(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  if (!grid || grid.length !== W * H) return false;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    const row = grid.subarray(y * W, (y + 1) * W);
    if (row.some((v) => v === UNKNOWN)) return false;
    if (!same(lineClue(row), rows[y])) return false;
  }
  const col = new Int8Array(H);
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

function gridText(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const out = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ------------------------------------------------------- exact line solver
// Scratch buffers reused across calls (never allocated in the hot loop).
// fwd[j][i]: blocks 0..j-1 fit in [0,i) while covering every known FILLED
// cell in [0,i). bwd[j][i]: blocks j..k-1 fit in [i,L) covering every known
// FILLED cell in [i,L). A cell that can be empty in no placement is FILLED;
// one that can be filled in no placement is EMPTY; a cell that can be both
// stays UNKNOWN. Returns false when no placement is consistent.
let _fwd = new Uint8Array(0);
let _bwd = new Uint8Array(0);
let _preE = new Int32Array(0);
let _preF = new Int32Array(0);
let _mark = new Int32Array(0);
let _canE = new Uint8Array(0);

function ensureScratch(k, L) {
  const n = (k + 1) * (L + 1);
  if (_fwd.length < n) {
    _fwd = new Uint8Array(n);
    _bwd = new Uint8Array(n);
  }
  if (_preE.length < L + 1) {
    _preE = new Int32Array(L + 1);
    _preF = new Int32Array(L + 1);
  }
  if (_mark.length < L + 1) _mark = new Int32Array(L + 1);
  if (_canE.length < L) _canE = new Uint8Array(L);
}

function solveLine(line, L, clue, out) {
  const k = clue.length;
  const W = L + 1;
  ensureScratch(k, L);
  const fwd = _fwd;
  const bwd = _bwd;
  const preE = _preE;
  const preF = _preF;
  preE[0] = 0;
  preF[0] = 0;
  for (let i = 0; i < L; i++) {
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;
  const noFilled = (a, b) => preF[b] - preF[a] === 0;

  // Forward table. fwd[0][i]: no FILLED cell in [0,i). fwd[j][0] = 0 for j>=1.
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      // Last prefix cell empty: blocks already fit in the shorter prefix.
      if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
      // Or block j-1 ends exactly at i.
      if (ok === 0) {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) {
            if (fwd[s] === 1) ok = 1;
          } else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) {
            ok = 1;
          }
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (fwd[k * W + L] !== 1) return false;

  // Backward table. bwd[k][i]: no FILLED cell in [i,L). bwd[j][L] = 0 for j<k.
  for (let i = 0; i <= L; i++) bwd[k * W + i] = noFilled(i, L) ? 1 : 0;
  for (let j = 0; j < k; j++) bwd[j * W + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      // First suffix cell empty: blocks already fit in the shorter suffix.
      if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
      // Or block j starts exactly at i.
      if (ok === 0) {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) {
            if (bwd[k * W + e] === 1) ok = 1;
          } else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) {
            ok = 1;
          }
        }
      }
      bwd[base + i] = ok;
    }
  }

  // Cell c can be empty: j blocks cover [0,c), the rest cover [c+1,L).
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) {
      _canE[c] = 0;
      continue;
    }
    let canEmpty = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) {
        canEmpty = 1;
        break;
      }
    }
    _canE[c] = canEmpty;
  }
  // Cell c can be filled: some block placement covers it (difference array).
  for (let i = 0; i <= L; i++) _mark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right =
        j === k - 1 ? bwd[k * W + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W + e + 1] === 1;
      if (!right) continue;
      _mark[s]++;
      _mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += _mark[c];
    const canFill = run > 0;
    if (line[c] === FILLED) {
      out[c] = FILLED;
      continue;
    }
    const canEmpty = _canE[c] === 1;
    if (!canFill && !canEmpty) return false;
    out[c] = canFill && canEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

// ------------------------------------------------------------ state & search
function createState(puzzle, workLimit, lineSolver) {
  return {
    grid: new Int8Array(puzzle.width * puzzle.height),
    trail: [], // cell indexes changed (always from UNKNOWN), in order
    work: 0, // line solves spent so far
    workLimit,
    aborted: false,
    solveLine: lineSolver || solveLine,
    // Reused scratch — no allocation in the hot loop (audit M-2: per-call
    // buffers and per-cell trial arrays pushed peak RSS toward the 512 MB
    // grader limit). propagate buffers, dirty flags, probing settle buffers
    // and agreement stamps all live here for the puzzle's lifetime.
    lineBuf: new Int8Array(Math.max(puzzle.width, puzzle.height)),
    outBuf: new Int8Array(Math.max(puzzle.width, puzzle.height)),
    queueBuf: [],
    inQueueBuf: new Uint8Array(puzzle.width + puzzle.height),
    dirtyR: new Uint8Array(puzzle.height),
    dirtyC: new Uint8Array(puzzle.width),
    singleBuf: new Int32Array(2),
    settleA: new Int32Array(1024),
    settleB: new Int32Array(1024),
    agreeBuf: new Int32Array(1024),
    stamp: new Int32Array(puzzle.width * puzzle.height),
    stampVal: new Int8Array(puzzle.width * puzzle.height),
    stampGen: 0,
  };
}

// Grow (and remember) one of the flat settle buffers: 0 = settleA,
// 1 = settleB, 2 = agreeBuf. Buffers hold [cell, value] pairs, 2 ints each.
function settleBuf(st, which, need) {
  let buf = which === 0 ? st.settleA : which === 1 ? st.settleB : st.agreeBuf;
  if (buf.length < need) {
    buf = new Int32Array(Math.max(need, buf.length * 2));
    if (which === 0) st.settleA = buf;
    else if (which === 1) st.settleB = buf;
    else st.agreeBuf = buf;
  }
  return buf;
}

// Rewind the trail to `mark`; every changed cell returns to UNKNOWN.
function undoTo(st, mark) {
  for (let i = st.trail.length - 1; i >= mark; i--) st.grid[st.trail[i]] = UNKNOWN;
  st.trail.length = mark;
}

// Propagate to a fixpoint over the dirty rows/columns. Returns
// 'contradiction' or 'stuck' (fixpoint reached, not necessarily complete).
// Every cell change is recorded on the trail.
function propagate(st, pz, rowDirty, colDirty) {
  const { width: W, height: H } = pz;
  const n = W + H;
  const queue = st.queueBuf;
  queue.length = 0;
  const inQueue = st.inQueueBuf;
  inQueue.fill(0);
  const enqueue = (id) => {
    if (!inQueue[id]) {
      inQueue[id] = 1;
      queue.push(id);
    }
  };
  for (let y = 0; y < H; y++) if (rowDirty[y]) enqueue(y);
  for (let x = 0; x < W; x++) if (colDirty[x]) enqueue(H + x);
  const line = st.lineBuf;
  const out = st.outBuf;
  const sl = st.solveLine;
  let head = 0;
  while (head < queue.length) {
    const id = queue[head++];
    inQueue[id] = 0;
    if (id < H) rowDirty[id] = 0;
    else colDirty[id - H] = 0;
    if (id < H) {
      const y = id;
      for (let x = 0; x < W; x++) line[x] = st.grid[y * W + x];
      if (++st.work > st.workLimit) {
        st.aborted = true;
        return 'stuck';
      }
      if (!sl(line, W, pz.rows[y], out)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (out[x] !== line[x]) {
          const c = y * W + x;
          st.grid[c] = out[x];
          st.trail.push(c);
          if (!colDirty[x]) {
            colDirty[x] = 1;
            enqueue(H + x);
          }
        }
      }
    } else {
      const x = id - H;
      for (let y = 0; y < H; y++) line[y] = st.grid[y * W + x];
      if (++st.work > st.workLimit) {
        st.aborted = true;
        return 'stuck';
      }
      if (!sl(line, H, pz.cols[x], out)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (out[y] !== line[y]) {
          const c = y * W + x;
          st.grid[c] = out[y];
          st.trail.push(c);
          if (!rowDirty[y]) {
            rowDirty[y] = 1;
            enqueue(y);
          }
        }
      }
    }
  }
  return 'stuck';
}

function propagateAll(st, pz) {
  st.dirtyR.fill(1);
  st.dirtyC.fill(1);
  return propagate(st, pz, st.dirtyR, st.dirtyC);
}

function isComplete(st) {
  for (let i = 0; i < st.grid.length; i++) if (st.grid[i] === UNKNOWN) return false;
  return true;
}

// Branch cell: first UNKNOWN cell of the row/column with the fewest UNKNOWN
// cells (rows first, then columns, lowest index wins ties).
function pickCell(st, pz) {
  const { width: W, height: H } = pz;
  let best = -1;
  let bestN = Infinity;
  for (let y = 0; y < H; y++) {
    let count = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (st.grid[y * W + x] === UNKNOWN) {
        count++;
        if (first < 0) first = y * W + x;
      }
    }
    if (count > 0 && count < bestN) {
      bestN = count;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let count = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (st.grid[y * W + x] === UNKNOWN) {
        count++;
        if (first < 0) first = y * W + x;
      }
    }
    if (count > 0 && count < bestN) {
      bestN = count;
      best = first;
    }
  }
  return best;
}

// Set one cell, then propagate from its row and column only.
function setAndPropagate(st, pz, cell, value) {
  const mark = st.trail.length;
  st.grid[cell] = value;
  st.trail.push(cell);
  const rowDirty = st.dirtyR;
  const colDirty = st.dirtyC;
  rowDirty.fill(0);
  colDirty.fill(0);
  rowDirty[(cell / pz.width) | 0] = 1;
  colDirty[cell % pz.width] = 1;
  const status = propagate(st, pz, rowDirty, colDirty);
  return { status, mark };
}

// Memoised line solver. The key is a 32-bit hash over the clue and the
// line state — building a string key per call was the largest transient
// allocation in the run (audit M-2). A hit is verified against the stored
// line copy and the clue reference (the puzzle's own clue arrays are stable
// objects), so a hash collision can only cost a recompute, never a wrong
// answer. Results live in one flat arena buffer that is reused for the
// whole run (cleared, not reallocated, when the table fills): a miss
// allocates no typed-array copy at all. The table is cleared (not grown)
// when full. One solver instance is shared across the run's puzzles; clue
// references differ per puzzle, so no cross-puzzle false hit is possible.
function makeCachedLineSolver(limit = 100000) {
  const cache = new Map();
  let arena = new Int8Array(1 << 20);
  let arenaUsed = 0;
  function ensureArena(need) {
    if (arenaUsed + need > arena.length) {
      const grown = new Int8Array(Math.max(arena.length * 2, arenaUsed + need));
      grown.set(arena.subarray(0, arenaUsed));
      arena = grown;
    }
  }
  function cached(line, L, clue, out) {
    let h = 2166136261 >>> 0;
    for (let i = 0; i < clue.length; i++) {
      h ^= clue[i] + 1;
      h = Math.imul(h, 16777619);
    }
    h ^= 0xff;
    h = Math.imul(h, 16777619);
    for (let i = 0; i < L; i++) {
      h ^= line[i] + 1;
      h = Math.imul(h, 16777619);
    }
    h >>>= 0;
    const hit = cache.get(h);
    if (hit !== undefined && hit.clue === clue && hit.len === L) {
      let same = true;
      for (let i = 0; i < L; i++) {
        if (arena[hit.off + i] !== line[i]) {
          same = false;
          break;
        }
      }
      if (same) {
        if (!hit.ok) return false;
        for (let i = 0; i < L; i++) out[i] = arena[hit.off + L + i];
        return true;
      }
    }
    const ok = solveLine(line, L, clue, out);
    if (cache.size >= limit) {
      cache.clear();
      arenaUsed = 0;
    }
    ensureArena(2 * L);
    const off = arenaUsed;
    for (let i = 0; i < L; i++) arena[off + i] = line[i];
    if (ok) for (let i = 0; i < L; i++) arena[off + L + i] = out[i];
    arenaUsed += 2 * L;
    cache.set(h, { clue, len: L, off, ok });
    return ok;
  }
  return cached;
}

// ------------------------------------------------------------ probing + DFS
// Trial: tentatively set one cell, propagate, record every cell the trial
// settled into the flat buffer `which` (0 = settleA, 1 = settleB; two ints
// per cell: index, value), then undo everything. Returns the trial outcome,
// how many cells settled, and a solved grid when the trial happened to
// finish the puzzle. The flat buffers are reused, so a trial allocates
// nothing per settled cell (audit M-2).
function trial(st, pz, cell, value, which) {
  const mark = st.trail.length;
  st.grid[cell] = value;
  st.trail.push(cell);
  const rowDirty = st.dirtyR;
  const colDirty = st.dirtyC;
  rowDirty.fill(0);
  colDirty.fill(0);
  rowDirty[(cell / pz.width) | 0] = 1;
  colDirty[cell % pz.width] = 1;
  const status = propagate(st, pz, rowDirty, colDirty);
  const n = st.trail.length - mark;
  const buf = settleBuf(st, which, n * 2);
  for (let i = 0; i < n; i++) {
    const c = st.trail[mark + i];
    buf[i * 2] = c;
    buf[i * 2 + 1] = st.grid[c];
  }
  let solvedGrid = null;
  if (status !== 'contradiction' && isComplete(st) && verifyPuzzle(pz, st.grid)) {
    solvedGrid = st.grid.slice();
  }
  undoTo(st, mark);
  return { status, count: n, solvedGrid };
}

// Commit `count` flat [cell, value] pairs from `buf` for real, then
// propagate from their rows and columns.
function commitCells(st, pz, buf, count) {
  for (let i = 0; i < count; i++) {
    const cell = buf[i * 2];
    st.grid[cell] = buf[i * 2 + 1];
    st.trail.push(cell);
  }
  const rowDirty = st.dirtyR;
  const colDirty = st.dirtyC;
  rowDirty.fill(0);
  colDirty.fill(0);
  for (let i = 0; i < count; i++) {
    const cell = buf[i * 2];
    rowDirty[(cell / pz.width) | 0] = 1;
    colDirty[cell % pz.width] = 1;
  }
  return propagate(st, pz, rowDirty, colDirty);
}

// FULL probing: sweep every UNKNOWN cell in row-major order with both
// values. A value that contradicts commits the opposite value (with all of
// its knock-on effects); cells both trials agree on are committed; the
// trial that settled the most cells becomes the DFS guess. Passes repeat
// until a full pass commits nothing. nodeWorkCap bounds the work spent on
// probing at one DFS node.
function probeFull(st, pz, nodeWorkCap = 60000) {
  const work0 = st.work;
  let best = null;
  // Commit helpers: a commit can settle any cell, including the cell already
  // recorded as `best` — so a stale `best` is dropped the moment its cell
  // stops being UNKNOWN (audit M-1: branching a committed cell let undoTo
  // erase a proven-forced value on backtrack).
  const commitList = (buf, count) => {
    const status = commitCells(st, pz, buf, count);
    if (best !== null && st.grid[best.cell] !== UNKNOWN) best = null;
    return status;
  };
  const commitCell = (cell, value) => {
    st.singleBuf[0] = cell;
    st.singleBuf[1] = value;
    return commitList(st.singleBuf, 1);
  };
  for (let pass = 0; ; pass++) {
    let moved = false;
    for (let cell = 0; cell < st.grid.length; cell++) {
      if (st.grid[cell] !== UNKNOWN) continue;
      if (st.work - work0 > nodeWorkCap || st.aborted) return { status: 'stuck', best };
      const a = trial(st, pz, cell, FILLED, 0);
      if (a.solvedGrid) return { status: 'solved', grid: a.solvedGrid };
      if (a.status === 'contradiction') {
        if (commitCell(cell, EMPTY) === 'contradiction' || st.aborted) {
          return { status: st.aborted ? 'stuck' : 'contradiction' };
        }
        moved = true;
        continue;
      }
      const b = trial(st, pz, cell, EMPTY, 1);
      if (b.solvedGrid) return { status: 'solved', grid: b.solvedGrid };
      if (b.status === 'contradiction') {
        if (commitCell(cell, FILLED) === 'contradiction' || st.aborted) {
          return { status: st.aborted ? 'stuck' : 'contradiction' };
        }
        moved = true;
        continue;
      }
      // Cells both trials agree on, via generation stamps (no Map, no
      // per-cell allocation): mark every cell trial A settled, then keep
      // the ones trial B settled to the same value.
      const bufA = st.settleA;
      const bufB = st.settleB;
      st.stampGen++;
      const gen = st.stampGen;
      for (let i = 0; i < a.count; i++) {
        const c = bufA[i * 2];
        st.stamp[c] = gen;
        st.stampVal[c] = bufA[i * 2 + 1];
      }
      const agree = settleBuf(st, 2, b.count * 2);
      let agreeCount = 0;
      for (let i = 0; i < b.count; i++) {
        const c = bufB[i * 2];
        if (st.stamp[c] === gen && st.stampVal[c] === bufB[i * 2 + 1]) {
          agree[agreeCount * 2] = c;
          agree[agreeCount * 2 + 1] = bufB[i * 2 + 1];
          agreeCount++;
        }
      }
      if (agreeCount > 0) {
        if (commitList(agree, agreeCount) === 'contradiction' || st.aborted) {
          return { status: st.aborted ? 'stuck' : 'contradiction' };
        }
        moved = true;
        continue;
      }
      const score = Math.max(a.count, b.count);
      const value = a.count >= b.count ? FILLED : EMPTY;
      if (!best || score > best.score) best = { cell, value, score };
    }
    if (isComplete(st)) {
      return verifyPuzzle(pz, st.grid)
        ? { status: 'solved', grid: st.grid.slice() }
        : { status: 'contradiction' };
    }
    if (!moved) return { status: 'stuck', best };
  }
}

function dfs(st, pz) {
  if (st.aborted) return null;
  if (isComplete(st)) return verifyPuzzle(pz, st.grid) ? st.grid.slice() : null;
  const pr = probeFull(st, pz, 60000);
  if (pr.status === 'solved') return pr.grid;
  if (pr.status === 'contradiction' || st.aborted) return null;
  let cell;
  let order;
  // The probing guess is only usable while its cell is still UNKNOWN; a
  // commit made during probing may have settled it meanwhile (audit M-1).
  if (pr.best && st.grid[pr.best.cell] === UNKNOWN) {
    cell = pr.best.cell;
    order = pr.best.value === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
  } else {
    cell = pickCell(st, pz);
    order = [FILLED, EMPTY];
  }
  if (cell < 0) return null;
  for (const value of order) {
    const { status, mark } = setAndPropagate(st, pz, cell, value);
    let found = null;
    if (status !== 'contradiction' && !st.aborted) {
      if (isComplete(st)) {
        if (verifyPuzzle(pz, st.grid)) found = st.grid.slice();
      } else {
        found = dfs(st, pz);
      }
    }
    undoTo(st, mark);
    if (found) return found;
    if (st.aborted) return null;
  }
  return null;
}

// Solve one puzzle. `lineSolver` is the run's shared memoised line solver.
// Returns the solved grid, or null when the work budget ran out (the caller
// then answers with an all-empty grid).
function solvePuzzle(puzzle, lineSolver) {
  const workLimit = WORK_PER_CELL * puzzle.width * puzzle.height;
  const st = createState(puzzle, workLimit, lineSolver);
  const status = propagateAll(st, puzzle);
  if (status === 'contradiction' || st.aborted) return null;
  if (isComplete(st)) {
    return verifyPuzzle(puzzle, st.grid) ? st.grid.slice() : null;
  }
  return dfs(st, puzzle);
}

// ------------------------------------------------------------------- driver
// One run answers every instance in /input (or MAKEFUN_INPUT_DIR) and writes
// /output/<id>/solution.txt (or MAKEFUN_OUTPUT_DIR), creating directories.
// A puzzle that is not solved in budget is answered with an all-empty grid
// (all '.'), so every instance is always answered in format.
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const lineSolver = makeCachedLineSolver();

for (const id of readdirSync(IN_DIR).sort()) {
  if (!/^i\d+$/.test(id)) continue;
  const puzzle = parsePuzzle(readFileSync(join(IN_DIR, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle, lineSolver);
  const text = grid ? gridText(puzzle, grid) : gridText(puzzle, new Int8Array(puzzle.width * puzzle.height));
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), text);
}
