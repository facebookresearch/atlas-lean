/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Kasai's predecessor scan on the word RAM

For a word over a linearly ordered alphabet and its zero-based suffix array, the program first
inverts the supplied array, then scans in text order. The text needs only equality tests: for
any list with decidable equality, a permutation of the machine words can rename the letters'
first-occurrence indices. The permutation is part of the description of the input, not an
operation available to the program. The instruction list, memory layout and comparison counter
are specified here.

Source: ATLAS, *Kasai et al.: the LCP array in linear time*, statement. The page credits
T. Kasai, G. Lee, H. Arimura, S. Arikawa and K. Park, *Linear-Time Longest-Common-Prefix
Computation in Suffix Arrays and Its Applications*, CPM 2001, LNCS 2089 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuffixArray.KasaiRAM

open Cslib.Computability.Machines.WordRAM

/-- The bit width for an input of `m` words is two plus the integer binary logarithm of `m`,
with logarithm zero at zero. -/
def width (m : ℕ) : ℕ := m.log2 + 2

/-- The width for `m` input words satisfies the logarithmic upper bound of the fine-grained
word RAM. -/
theorem fineGrainedWidth : FineGrainedWidth width := by
  rw [fineGrainedWidth_iff]
  refine ⟨3, 2, fun m hm => ?_⟩
  have : 1 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr hm
  unfold width
  omega

/-- For every input size `m`, twice that many cells are addressable at the chosen width. -/
theorem space_le (m : ℕ) : 2 * m ≤ 2 ^ width m := by
  by_cases hm : m = 0
  · simp [hm]
  have h : m < 2 ^ (m.log2 + 1) := (Nat.log2_lt hm).mp (Nat.lt_succ_self _)
  rw [width, Nat.pow_succ]
  omega

/-- Input for a list `s` of length `n` with decidable letter equality, a list `sa` of natural
numbers and any permutation `ρ` of the machine words at width `width (2 * n + 1)`. Cell zero
holds `n`. The next `n` cells hold the first-occurrence indices of the letters, renamed by `ρ`;
the next `n` hold the first `n` entries of `sa`, padded with zeros and reduced to the word
width. In particular a supplied suffix array fits with no padding or reduction. -/
def input {α : Type*} [eq : DecidableEq α] (s : List α) (sa : List ℕ)
    (ρ : Equiv.Perm (BitVec (width (2 * s.length + 1)))) :
    Fin (2 * s.length + 1) → BitVec (width (2 * s.length + 1)) := fun a =>
  if a.val = 0 then BitVec.ofNat _ s.length
  else if h : a.val - 1 < s.length then ρ (BitVec.ofNat _ (s.idxOf s[a.val - 1]))
  else BitVec.ofNat _ (sa.getD (a.val - 1 - s.length) 0)

/-- For a list `s` with decidable letter equality, any list `sa` of natural numbers, any
permutation `ρ` of the input word values and positions `i,j` in `s`, the two encoded letters
compare equal exactly when the original letters do. -/
theorem input_eq_iff {α : Type*} [eq : DecidableEq α] (s : List α) (sa : List ℕ)
    (ρ : Equiv.Perm (BitVec (width (2 * s.length + 1)))) (i j : Fin s.length) :
    input s sa ρ ⟨i.val + 1, by omega⟩ = input s sa ρ ⟨j.val + 1, by omega⟩ ↔
      s[i.val] = s[j.val] := by
  have bound (p : Fin s.length) : s.idxOf s[p.val] < 2 ^ width (2 * s.length + 1) := by
    have := List.idxOf_lt_length_of_mem (List.getElem_mem (l := s) p.isLt)
    have := space_le (2 * s.length + 1)
    omega
  simp only [input, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, i.isLt, j.isLt, dite_eq_left,
    Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    have he := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound i),
      Nat.mod_eq_of_lt (bound j)] at he
    exact (List.idxOf_inj (List.getElem_mem i.isLt)).mp he
  · intro h
    rw [h]

/-- **Kasai's predecessor scan.** For a word of length `n` over a linearly ordered alphabet
and its suffix array in the layout of `input`, the first loop writes the inverse permutation
at `2n + 1`. The second visits positions `i` from zero to `n - 1`. Rank zero resets the carried
length `h` to zero. At rank `r > 0` it compares letters with the suffix at row `r - 1` from
offset `h`, extending `h` until a mismatch or an end. It stores `h` at output index `r - 1`
and decrements it if positive. Both loops are empty for the empty word.

Source: ATLAS, *Kasai et al.: the LCP array in linear time*, statement, for the scan.
The instruction sequence and layout are specific to this implementation. -/
def program : List Instruction :=
  [ -- Registers 0 and 1 are constants, 2 holds n, 3–5 are array bases, 6 is a flag.
    .load 2 0,             --  0
    .literal 1 1,
    .compute 3 .add 2 1,   -- SA starts at n + 1
    .compute 4 .add 3 2,   -- rank starts at 2n + 1
    .compute 5 .add 4 2,   -- LCP starts at 3n + 1
    .compute 6 .lt 7 2,    --  5: r < n?
    .branch 6 13 7,
    .compute 8 .add 3 7,
    .load 8 8,
    .compute 8 .add 4 8,
    .store 8 7,            -- 10: rank[SA[r]] := r
    .compute 7 .add 7 1,
    .branch 0 5 5,
    -- Registers 9, 10 and 11 hold i, h and the predecessor j respectively.
    .compute 6 .lt 9 2,    -- 13: i < n?
    .branch 6 43 15,
    .compute 8 .add 4 9,
    .load 7 8,             -- r := rank[i]
    .branch 7 18 20,
    .literal 10 0,         -- 18: no predecessor
    .branch 0 41 41,
    .compute 7 .sub 7 1,   -- 20: r - 1
    .compute 8 .add 3 7,
    .load 11 8,            -- j := SA[r - 1]
    .compute 12 .add 9 10, -- 23: i + h
    .compute 6 .lt 12 2,
    .branch 6 37 26,
    .compute 13 .add 11 10,
    .compute 6 .lt 13 2,   -- j + h < n?
    .branch 6 37 29,
    .compute 12 .add 12 1,
    .compute 13 .add 13 1,
    .load 12 12,
    .load 13 13,
    .compute 6 .eq 12 13,  -- 33: the only letter comparison
    .branch 6 37 35,
    .compute 10 .add 10 1,
    .branch 0 23 23,
    .compute 8 .add 5 7,   -- 37: LCP[r - 1] := h
    .store 8 10,
    .branch 10 41 40,
    .compute 10 .sub 10 1,
    .compute 9 .add 9 1,   -- 41: advance i
    .branch 0 13 13 ]

/-- For `m` input words `x` of width `width m`, start at instruction zero with the input
followed by `m` zero cells and all registers zero. -/
def start {m : ℕ} (x : Fin m → BitVec (width m)) : State (width m) (2 * m) where
  pc := 0
  reg := fun _ => 0
  mem := fun a => if h : a.val < m then x ⟨a.val, h⟩ else 0

/-- On any `m` input words `x` of width `width m`, running the scan in twice the input space
for exactly `t` instructions with final state `z` is equivalent to exact execution from `start x`
returning `z` at `t`. -/
theorem runsIn_iff_runExact {m : ℕ} (x : Fin m → BitVec (width m)) (t : ℕ)
    (z : State (width m) (2 * m)) :
    RunsIn program width (2 * ·) x t z ↔ runExact program t (start x) = some z := by
  rw [runsIn_iff]
  exact and_iff_right (fun k => ⟨by omega, space_le k⟩)

/-- Number of equality instructions executed by `program` from a state of any width and memory
size in at most `t` steps, stopping at halt or failure. Only the comparison of the two text
letters uses equality; loop bounds use strict order. This counts matches and mismatches in
natural numbers, not in a wrapping register. -/
def comparisons {w S : ℕ} : ℕ → State w S → ℕ
  | 0, _ => 0
  | t + 1, z =>
    match program[z.pc]? with
    | none => 0
    | some instr =>
      match step instr z with
      | none => 0
      | some next =>
        let rest := comparisons t next
        match instr with
        | .compute _ .eq _ _ => rest + 1
        | _ => rest

/-- For a text length `n` and a state with `2 * (2 * n + 1)` cells of the chosen input width,
read the `n - 1` unsigned output words starting at cell `3n + 1`. Lengths zero and one give the
empty list. -/
def output (n : ℕ) (z : State (width (2 * n + 1)) (2 * (2 * n + 1))) : List ℕ :=
  List.ofFn fun r : Fin (n - 1) => (z.mem ⟨3 * n + 1 + r.val, by omega⟩).toNat

end Cslib.Algorithms.Lean.SuffixArray.KasaiRAM
