/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.FoldedWindowUnpacking
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Partially correct folded blocks over the eleven-element field

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Construction 5.23 and Theorem 5.24, Step 0, pp. 148–149; these concrete boundary and padding checks are local examples.
-/

open Cslib.CodingTheory.FoldedWindow Finset Polynomial
private abbrev F := ZMod 11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private def g : Fˣ := Units.mk0 2 (by decide)
private lemma ord : orderOf g = 10 := by
  apply (orderOf_eq_iff (by decide)).mpr; refine ⟨by decide, ?_⟩
  intro j hj h; interval_cases j <;> first | omega | decide
private lemma used : 2 * 4 ≤ orderOf g := by rw [ord]; decide
private def recv (i : Fin 2) (j : Fin 4) : F := if i = 1 ∧ j = 3 then 0 else site g i j
private abbrev e := starts g used (by decide : 0 < 3) (by decide : 3 ≤ 4)
private noncomputable abbrev U := unpack g used (by decide : 0 < 3) (by decide) recv (fun _ _ ↦ 1)

-- The second folded block is (5,10,9,0) instead of (5,10,9,7). Its first window still
-- agrees, but its last window does not. The zero site is not supplied by a folded block.
example : U (e (1, 0)) = ![5, 10, 9] ∧ U (e (1, 1)) = ![10, 9, 0] ∧ U 0 = fun _ ↦ 1 := by
  have H := assignments g used (by decide : 0 < 3) (by decide) recv (fun _ _ ↦ 1)
  exact ⟨(H.1 (1, 0)).trans (by decide), (H.1 (1, 1)).trans (by decide), H.2.2⟩

-- Modulo ten exponents, eight is in the unused tail; two is in a full block but cannot
-- start a complete width-three window. Exponent five is the last start of its block.
example : (g : F) ^ 8 ∉ Set.range e ∧ (g : F) ^ 2 ∉ Set.range e ∧ (g : F) ^ 5 ∈ Set.range e := by
  have hp : orderOf g = Fintype.card F - 1 := by rw [ord, ZMod.card]
  have H := assigned_iff g hp (by decide : 0 < 3) (by decide : 3 ≤ 4)
  exact ⟨fun h ↦ (by decide : ¬ (8 < 2 * 4 ∧ 8 % 4 ≤ 4 - 3)) ((H 8 (by decide)).mp h),
    fun h ↦ (by decide : ¬ (2 < 2 * 4 ∧ 2 % 4 ≤ 4 - 3)) ((H 2 (by decide)).mp h),
    (H 5 (by decide)).mpr (by decide)⟩

-- With five slots and width three, one scalar error at a boundary spoils just one start;
-- the same error in the middle spoils all three. No assumption about randomness is involved.
example : let bad (a : Fin 5) (_ : Fin 1) (i : Fin 5) : F := if a = i then 1 else 0
    let spoiled a := (univ.filter fun j ↦ window (by decide : 3 ≤ 5) (bad a) (0, j) ≠ 0).card
    spoiled 0 = 1 ∧ spoiled 2 = 3 := by decide
