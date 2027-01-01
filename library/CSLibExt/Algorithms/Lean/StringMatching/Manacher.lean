/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WordRAM

/-! # A word-RAM program for Manacher's scan -/

namespace Cslib.Algorithms.Lean.StringMatching

open Cslib.Computability.Machines.WordRAM

/-- **Input layout for Manacher's scan.** For a word $s$ of length $n$ over any alphabet and
any map from letters to $b$-bit words, use $3n+2$ cells. Cell zero holds $n$ modulo $2^b$,
cells $1$ through $n$ hold the letter codes in order, and the remaining $2n+1$ cells,
registers and program counter start at zero. -/
@[expose] public def manacherInput {α : Type*} {b : Nat} (s : List α) (code : α → BitVec b) :
    State b (3 * s.length + 2) where
  pc := 0
  reg := fun _ ↦ 0
  mem := fun a ↦ (BitVec.ofNat b s.length :: s.map code).getD a.val 0

/-- **Manacher's scan on the word RAM.** The program uses zeroed registers, the length $n$ at
address zero, one word per letter at addresses $1$ through $n$ and room for $2n+1$ output words.
It scans centers $c=0,\ldots,2n$ in order, tracking a center $C$ and its right endpoint $R$
(exclusive, in letters). For $c<2R$ it starts with the radius at $2C-c$ clipped to
$R-\lceil c/2\rceil$, otherwise with zero. It compares the two outside letters while in bounds,
extending on equality, and writes the radius to cell $n+1+c$. It replaces $C$ only for a larger
right endpoint and updates the start and length in registers 11 and 12 only for a longer factor.

Source: ATLAS, *Manacher's algorithm computes all palindromic radii in linear time*, algorithm
description. The register allocation and instruction sequence are chosen here. -/
@[expose] public def manacherProgram : List Instruction :=
  let r0 := 0
  let one := 1
  let n := 2
  let last := 3
  let base := 4
  let c := 5
  let center := 6
  let frontier := 7
  let lo := 8
  let hi := 9
  let radius := 10
  let bestStart := 11
  let bestLength := 12
  let tmp := 13
  let x := 14
  let y := 15
  [ .literal one 1,
    .load n r0,
    .compute last .add n n,
    .compute base .add n one,
    -- 4: [lo, hi) is the empty gap or the central letter.
    .compute lo .shr c one,
    .compute hi .sub c lo,
    .literal radius 0,
    .compute tmp .add frontier frontier,
    .compute tmp .lt c tmp,
    .branch tmp 20 10,
    -- 10: form C - (c - C) without needing a word large enough for 2C.
    .compute x .sub c center,
    .compute x .sub center x,
    .compute x .add base x,
    .load radius x,
    .compute y .sub frontier hi,
    .compute tmp .lt y radius,
    .branch tmp 18 17,
    .compute radius .add y r0,
    .compute lo .sub lo radius,
    .compute hi .add hi radius,
    -- 20: letter indices lo - 1 and hi have addresses lo and hi + 1.
    .branch lo 32 21,
    .compute tmp .lt hi n,
    .branch tmp 32 23,
    .load x lo,
    .compute y .add hi one,
    .load y y,
    .compute tmp .eq x y,
    .branch tmp 32 28,
    .compute lo .sub lo one,
    .compute hi .add hi one,
    .compute radius .add radius one,
    .branch r0 20 20,
    -- 32: record the result and update the rightmost palindrome.
    .compute tmp .add base c,
    .store tmp radius,
    .compute tmp .lt frontier hi,
    .branch tmp 38 36,
    .compute frontier .add hi r0,
    .compute center .add c r0,
    -- 38: compare lengths, not radii, across the two parities.
    .compute tmp .sub hi lo,
    .compute x .lt bestLength tmp,
    .branch x 43 41,
    .compute bestStart .add lo r0,
    .compute bestLength .add tmp r0,
    -- 43: halt at 47 after the terminal gap.
    .compute tmp .lt c last,
    .branch tmp 47 45,
    .compute c .add c one,
    .branch r0 4 4 ]

end Cslib.Algorithms.Lean.StringMatching
