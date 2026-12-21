/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.FoldableLinearCode
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Foldable code regressions over a binary field and over the rationals -/

namespace Cslib.CodingTheory.FoldableLinearCode.Tests

open Matrix LinearCode

private def binaryGenerators (i : Fin 2) :
    Matrix (Fin (1 * 2 ^ i.val)) (Fin ((1 * 1) * 2 ^ i.val)) (ZMod 2) :=
  Fin.cases 1 (fun j => Fin.cases !![1, 1; 0, 1] (fun k => k.elim0) j) i

private def binary : FoldableLinearCode (ZMod 2) 1 1 1 where
  rate_pos := by decide
  base_pos := by decide
  generator := binaryGenerators
  base_rank := by
    change (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)).rank = 1
    simp
  leftScale _ _ := 0
  rightScale _ _ := 1
  scale_ne _ _ := by decide
  blocks i := by
    fin_cases i
    decide

-- In characteristic two, independent row-vector multiplication gives 10 from message 11.
-- The first diagonal is zero, but the difference of the diagonals is invertible.
example : (![1, 1] : Fin 2 → ZMod 2) ᵥ* binaryGenerators 1 = ![1, 0] := by decide
example : ((1 : ZMod 2) - 0) / (0 - 1) = 1 := by
  apply (div_eq_iff (by decide : (0 : ZMod 2) - 1 ≠ 0)).2
  decide
example : Module.finrank (ZMod 2) (ofGenerator (binary.generator 1)) = 2 :=
  binary.finrank_ofGenerator 1

private def rationalGenerators (i : Fin 2) :
    Matrix (Fin (1 * 2 ^ i.val)) (Fin ((2 * 1) * 2 ^ i.val)) ℚ :=
  Fin.cases !![1, 2] (fun j => Fin.cases !![1, 2, 1, 2; 2, 6, 5, 14] (fun k => k.elim0) j) i

private def rational : FoldableLinearCode ℚ 2 1 1 where
  rate_pos := by decide
  base_pos := by decide
  generator := rationalGenerators
  base_rank := by
    let G : Matrix (Fin 1) (Fin 2) ℚ := rationalGenerators 0
    have hsub : G.submatrix id (fun _ : Fin 1 => 0) = 1 := by decide
    have h := rank_submatrix_le G id (fun _ : Fin 1 => 0)
    rw [hsub, rank_one, Fintype.card_fin] at h
    exact le_antisymm (by simpa using rank_le_card_height G) h
  leftScale i := Fin.cases ![2, 3] (fun j => j.elim0) i
  rightScale i := Fin.cases ![5, 7] (fun j => j.elim0) i
  scale_ne i j := by
    fin_cases i
    fin_cases j <;> decide
  blocks i := by
    fin_cases i
    decide +kernel

-- The contiguous message halves (3) and (4) encode first to (3,6) and (4,8).
-- Direct multiplication of the displayed generator gives all four coordinates.
example : (![3, 4] : Fin 2 → ℚ) ᵥ* rationalGenerators 1 = ![11, 30, 23, 62] := by decide +kernel

-- The second coordinate uses its own diagonal difference; recovery gives (6,8), not (3,4).
example : let v := ((30 : ℚ) - 62) / (3 - 7); (30 - v * 3, v) = (6, 8) := by norm_num

example (m : Fin 2 → ℚ) (j : Fin 2) := rational.recover_pair 0 m j

-- Coincident entries in just one coordinate would already make a folding step invalid.
example (C : FoldableLinearCode ℚ 2 1 1) (hL : C.leftScale 0 1 = 3)
    (hR : C.rightScale 0 1 = 3) : False := C.scale_ne 0 1 (hL.trans hR.symm)

private def depthZero : FoldableLinearCode ℚ 1 1 0 where
  rate_pos := by decide
  base_pos := by decide
  generator _ := 1
  base_rank := by simp
  leftScale i := i.elim0
  rightScale i := i.elim0
  scale_ne i := i.elim0
  blocks i := i.elim0

example : Module.finrank ℚ (ofGenerator (depthZero.generator 0)) = 1 :=
  depthZero.finrank_ofGenerator 0

end Cslib.CodingTheory.FoldableLinearCode.Tests
