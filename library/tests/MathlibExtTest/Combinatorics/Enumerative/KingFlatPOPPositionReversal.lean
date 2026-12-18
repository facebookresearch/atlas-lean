/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Combinatorics.Enumerative.KingFlatPOPCoefficientEvaluation
import MathlibExt.Combinatorics.Enumerative.KingFlatPOPPositionReversal

/-! # Tests for position reversal of king permutations -/

namespace MetaMathlibExt

private def weights : Fin 4 → ℤ := ![2, 3, 5, 7]

private def swapPairs : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

-- The empty king permutation avoids both patterns and contributes the constant monomial 1.
example : MvPolynomial.eval weights (PowerSeries.coeff 0 (kingFlatPOPBelowGF 2)) = 1 ∧
    MvPolynomial.eval (weights ∘ swapPairs) (PowerSeries.coeff 0 (kingFlatPOPBelowGF 1)) = 1 := by
  rw [eval_coeff_kingFlatPOPBelowGF, eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

-- In one-based notation this king is 42531.
private def sampleKing : Equiv.Perm (Fin 5) :=
  ⟨![3, 1, 4, 2, 0], ![4, 1, 3, 0, 2], by decide, by decide⟩

private def reversedSampleKing : Equiv.Perm (Fin 5) := Fin.revPerm.trans sampleKing

example : IsKingPerm sampleKing ∧ IsKingPerm reversedSampleKing := by
  simp only [isKingPerm_iff]
  decide

-- The first four entries witness P₂; the last four entries of the reverse witness P₃.
example : ContainsFlatPOPBelow sampleKing 1 ∧ ContainsFlatPOPBelow reversedSampleKing 2 := by
  simp only [containsFlatPOPBelow_iff]
  constructor
  · exact ⟨OrderEmbedding.ofStrictMono (fun i : Fin 4 => ⟨i, i.isLt.trans (by decide)⟩)
      (fun _ _ h => h), by decide⟩
  · exact ⟨OrderEmbedding.ofStrictMono Fin.succ (fun _ _ h => Nat.succ_lt_succ h), by decide⟩

-- At length five, P₃ and P₂ each have three avoiders. For P₃ the statistic tuples
-- (asc, des, left max, right max) are (1,3,2,3), (2,2,2,2), and (2,2,3,2).
example : MvPolynomial.eval weights (PowerSeries.coeff 5 (kingFlatPOPBelowGF 2)) = 727650 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

example : MvPolynomial.eval (weights ∘ swapPairs)
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 1)) = 727650 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

example : MvPolynomial.eval (weights ∘ Equiv.swap 0 1)
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 1)) = 683550 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

example : MvPolynomial.eval (weights ∘ Equiv.swap 2 3)
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 1)) = 470400 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

example : MvPolynomial.eval weights (PowerSeries.coeff 5 (kingFlatPOPBelowGF 2)) =
    MvPolynomial.eval (weights ∘ swapPairs) (PowerSeries.coeff 5 (kingFlatPOPBelowGF 1)) := by
  rw [kingFlatPOPBelowGF_two_eq_rename, PowerSeries.coeff_map]
  exact MvPolynomial.eval_rename (k := ⇑swapPairs) weights
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 1))

-- P₄ has six length-five avoiders: the tuples (3,1,3,2), (3,1,3,1), (2,2,3,1),
-- and (2,2,2,2) occur once each, and (2,2,3,2) occurs twice. Both swaps are necessary.
example : MvPolynomial.eval weights (PowerSeries.coeff 5 (kingFlatPOPBelowGF 3)) = 684600 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

example : MvPolynomial.eval (weights ∘ swapPairs)
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 0)) = 684600 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

example : MvPolynomial.eval (weights ∘ Equiv.swap 0 1)
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 0)) = 970200 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

example : MvPolynomial.eval (weights ∘ Equiv.swap 2 3)
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 0)) = 894600 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

example : MvPolynomial.eval weights (PowerSeries.coeff 5 (kingFlatPOPBelowGF 3)) =
    MvPolynomial.eval (weights ∘ swapPairs) (PowerSeries.coeff 5 (kingFlatPOPBelowGF 0)) := by
  rw [kingFlatPOPBelowGF_three_eq_rename, PowerSeries.coeff_map]
  exact MvPolynomial.eval_rename (k := ⇑swapPairs) weights
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 0))

end MetaMathlibExt
