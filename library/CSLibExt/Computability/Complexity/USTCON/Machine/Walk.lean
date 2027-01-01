/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Scanner

/-! # Register-level edge-list walk

The comparator streams the low bits of two labels. Its last unequal pair determines the
order, including the one extra high bit required when a nonempty numeral ends in false.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open Cslib.Complexity.FOTC.Internal _root_.Turing
open Blocks

namespace Blocks

/-- **Read a canonical numeral bit.** The cursor and exclusive end refer to physical positions.
While raw bits remain, read one, advance by the field stride, and save whether an extra high
one would be needed if this were the last raw bit. After the raw bits, consume the saved one
at most once, then supply zeros. Mark register 34 if any bit was consumed. -/
def numeralBit (cursor limit extra dest : Reg) (advance : Reg → Block) : Block :=
  .branch (ltR cursor limit)
    (series [readAt cursor, copy 8 dest,
      .branch (eqR dest 0) (copy 1 extra) (clear extra), advance cursor, copy 1 34])
    (series [copy extra dest, .branch (eqR extra 1) (copy 1 34) nop, clear extra])

/-- **Compare labels in two input spans.** Write zero, one, or two to register 35 according
as the first value is equal to, less than, or greater than the second. The input head starts
and ends at the first cell. With valid cursor advances the only registers that can change are
7 and 8 (input reads), 28 through 34 (comparison scratch), and 35 (the result). -/
def compareSpans (aStart aEnd bStart bEnd : Reg) (advanceA advanceB : Reg → Block) : Block :=
  series [copy aStart 28, copy bStart 29, clear 30, clear 31, copy 1 34, clear 35,
    .loop (eqR 34 1) (series [clear 34, numeralBit 28 aEnd 30 32 advanceA,
      numeralBit 29 bEnd 31 33 advanceB,
      .branch (eqR 32 33) nop (.branch (eqR 33 1) (copy 1 35) (copy 2 35))])]

/-- **Advance through the current label.** Tag zero denotes the source span (stride two), one
an edge's first endpoint (stride eight), and two its second endpoint (stride four). -/
def advanceCurrent (cursor : Reg) : Block := .branch (eqR 19 0) (bump 2 cursor)
  (.branch (eqR 19 1) (bump 8 cursor) (bump 4 cursor))

/-- **Target visit test.** Compare the current label to the input target, accepting immediately
on equality and continuing otherwise. -/
def checkTarget : Block := series [compareSpans 17 18 15 16 advanceCurrent (bump 1),
  .branch (eqR 35 0) (stop true) nop]

/-- **Try the selected edge.** Both endpoints must be valid. If the current label equals an
endpoint, remember the opposite span as the current vertex. Otherwise the walk stays put. -/
def crossEdge : Block := series [compareSpans 22 23 9 10 (bump 8) (bump 2),
  .branch (eqR 35 1) (series [compareSpans 24 25 9 10 (bump 4) (bump 2),
    .branch (eqR 35 1) (series [compareSpans 17 18 22 23 advanceCurrent (bump 8),
      .branch (eqR 35 0) (series [copy 24 17, copy 25 18, copy 2 19])
        (series [compareSpans 17 18 24 25 advanceCurrent (bump 4),
          .branch (eqR 35 0) (series [copy 22 17, copy 23 18, copy 1 19]) nop])]) nop]) nop]

/-- **A port selection on the tape machine.** Fill register 5 with fair bits. If the resulting
index is below the number of edges, seek its pair and try the transposition. Then test for a
visit to the target. -/
def walkStep : Block := series [guess 5, .branch (ltR 5 4)
  (series [copy 11 6, clear 46, .loop (ltR 46 5) (series [readEdge, inc 46]), readEdge,
    crossEdge]) nop, checkTarget]

/-- **Positive-length mixed-radix loop.** For input length $N>0$ and more than $2N+1$ guard
tests, the body runs $2N+1$ times unless it halts early. The index, phase and running flag
occupy registers $(38,39,40)$ or $(41,42,43)$, disjoint from the input fields, current slot
and register 45. This count assumes that each normal return preserves the three counters
and the six in register 45, and that the updated slot and coin cursor represent the next
walk state. -/
def twicePlusOne (idx phase running : Reg) (body : Block) : Block :=
  series [clear idx, clear phase, copy 1 running, .loop (eqR running 1) (series [body,
    .branch (eqR idx 3) (.branch (eqR phase 0) (series [copy 1 phase, copy 1 idx])
      (clear running)) (inc idx)])]

/-- **The innermost six repetitions.** Register 44 counts from zero to the constant six in
register 45. No other clock register changes at normal exit. -/
def sixSteps : Block := series [clear 44, .loop (ltR 44 45) (series [walkStep, inc 44])]

/-- **Walk clock in bounded registers.** With six representable and stored in register 45,
six choices per inner iteration, two loops of $2N+1$ iterations and an outer loop of $N+1$
iterations give the horizon $3(2N+1)^2(2N+2)$ for input length $N>0$, unless a visit halts
the walk sooner. No register stores this product. -/
def clockedWalk : Block := series [clear 36, copy 1 37,
  .loop (eqR 37 1) (series [twicePlusOne 38 39 40 (twicePlusOne 41 42 43 sixSteps),
    .branch (eqR 36 3) (clear 37) (inc 36)])]

end Blocks

/-- **USTCON register program.** Validate all frames, check the source and target bounds,
start at the source, and accept on a visit. If the initial visit test fails and the edge list
is empty, reject without sampling a port. Otherwise run the clock and reject on exhaustion. -/
def walkCode : Block := series [measureInput, outerFields, validateEdges,
  compareSpans 13 14 9 10 (bump 2) (bump 2), guardR (eqR 35 1),
  compareSpans 15 16 9 10 (bump 1) (bump 2), guardR (eqR 35 1),
  copy 13 17, copy 14 18, clear 19, checkTarget, guardR (ltR 0 4),
  bump 6 45, clockedWalk, stop false]

/-- **Finite control of the edge-list machine.** Each state is a register-compiler phase over
48 registers and one of the finitely many addresses of the walk program. -/
abbrev WalkState := CompState 48 (Fin (walkCode.slots + 1))

/-- **Transition table for the encoded walk.** Compile the fixed edge-list program and use the
current fair coin precisely when the compiler writes a guessed bit. -/
def walkTable :
    Bool → WalkState → Option Bool → (Fin 48 → Option Bool) → Action 48 Bool WalkState :=
  table (by decide) walkCode.program

/-- **Space bound for the concrete walk table.** The number of distinct work cells nonblank
at any time through a finite horizon is at most $144(1+\lfloor\log_2(|x|+2)\rfloor)$ on
every coin sequence. -/
theorem walkTable_space (x : List Bool) (r : ℕ → Bool) (T : ℕ) :
    ({ij : Fin 48 × ℤ | ∃ t ≤ T,
      (Cslib.Complexity.Classes.coinRun .initScan walkTable x r t).workTapes ij.1 ij.2 ≠ none}
      : Set (Fin 48 × ℤ)).encard ≤ (144 * (Nat.log 2 (x.length + 2) + 1) : ℕ) :=
  table_space (by decide) walkCode.program x r T

end Cslib.Complexity.USTCON.Machine
