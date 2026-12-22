/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.MatrixMultiplication
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! Regressions for ordered play, matrix products, the payoff and a determined game. -/

open scoped BigOperators ENNReal
open Cslib.Games.MatrixMultiplication

namespace MatrixMultiplicationTest

noncomputable section

private def unrestricted (ι κ : Type*) : Arena ι κ where
  adam := Set.univ
  eve := Set.univ
  adam_nonempty := ⟨0, Set.mem_univ _⟩
  eve_nonempty := ⟨0, Set.mem_univ _⟩

private abbrev U := unrestricted Unit Unit
private abbrev S := unrestricted (Fin 2) (Fin 2)

private def choose (h : U.History) : U.adam :=
  ⟨fun _ _ => if h.isEmpty then 2 else 5, Set.mem_univ _⟩

private def mirror : U.EveStrategy := fun _ a => ⟨Matrix.transpose a.val, Set.mem_univ _⟩

-- The first move has already been appended when the second is chosen.
example : (U.playPrefix choose mirror 2).map (fun r => r.1.val () ()) = [2, 5] := by
  simp [Arena.playPrefix, Arena.step, choose]

-- Eve can read the current matrix rather than merely the preceding round.
example : (U.play choose mirror 1).2.val () () = 5 := by
  simp [Arena.play, Arena.playPrefix, Arena.step, choose, mirror]
  change (5 : ℝ) = 5
  rfl

private def swaps (k : ℕ) : S.Round :=
  (⟨if k = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0], Set.mem_univ _⟩,
    ⟨1, Set.mem_univ _⟩)

-- Reversing the two factors would move the nonzero entry to the other diagonal position.
example : S.product swaps 2 0 0 = 1 ∧ S.product swaps 2 1 1 = 0 := by
  norm_num [Arena.product, swaps, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private def signed : ℕ → S.Round := fun _ =>
  (⟨!![-2, 1; 0, 2], Set.mem_univ _⟩, ⟨1, Set.mem_univ _⟩)

-- The norm sums absolute values over both coordinates, not just one column or the signed sum.
example : S.rootValue signed 0 = ENNReal.ofReal 5 := by
  norm_num [Arena.rootValue, Arena.product, signed, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply, Real.rpow_one]

private def double : Matrix Unit Unit ℝ := fun _ _ => 2
private def unitMatrix : Matrix Unit Unit ℝ := 1

private def fixed : Arena Unit Unit where
  adam := {double}
  eve := {unitMatrix}
  adam_nonempty := ⟨double, by simp⟩
  eve_nonempty := ⟨unitMatrix, by simp⟩

private def fixedAdam : fixed.AdamStrategy := fun _ => ⟨double, by simp [fixed]⟩
private def fixedEve : fixed.EveStrategy := fun _ _ => ⟨unitMatrix, by simp [fixed]⟩

private def fixedPath : ℕ → fixed.Round := fun _ => (fixedAdam [], fixedEve [] (fixedAdam []))

private theorem fixed_play (σ : fixed.AdamStrategy) (τ : fixed.EveStrategy) :
    fixed.play σ τ = fixedPath := by
  funext n
  apply Prod.ext
  · apply Subtype.ext
    exact Set.mem_singleton_iff.mp (fixed.play σ τ n).1.property
  · apply Subtype.ext
    exact Set.mem_singleton_iff.mp (fixed.play σ τ n).2.property

private theorem fixed_product (n : ℕ) : fixed.product fixedPath n () () = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [Arena.product]
  | succ n ih =>
    simp [Arena.product, fixedPath, fixedAdam, fixedEve, double, unitMatrix, Matrix.mul_apply,
      ih, pow_succ]

private theorem fixed_root (n : ℕ) : fixed.rootValue fixedPath n = ENNReal.ofReal 2 := by
  unfold Arena.rootValue
  simp only [Fintype.sum_unique]
  change ENNReal.ofReal (|fixed.product fixedPath (n + 1) () ()| ^ ((↑(n + 1) : ℝ)⁻¹)) = _
  have h₂ : (0 : ℝ) ≤ 2 := by norm_num
  rw [fixed_product, abs_of_nonneg (pow_nonneg h₂ _), ← Real.rpow_natCast_mul h₂,
    mul_inv_cancel₀ (by positivity : (↑(n + 1) : ℝ) ≠ 0), Real.rpow_one]

private theorem fixed_payoff (σ : fixed.AdamStrategy) (τ : fixed.EveStrategy) :
    fixed.payoff (fixed.play σ τ) = ENNReal.ofReal 2 := by
  rw [fixed_play, Arena.payoff, show fixed.rootValue fixedPath = fun _ => ENNReal.ofReal 2 from
    funext fixed_root, Filter.limsup_const]

example : fixed.DeterminedWithValue (ENNReal.ofReal 2) :=
  ⟨⟨fixedAdam, fun τ => (fixed_payoff fixedAdam τ).le⟩,
    ⟨fixedEve, fun σ => (fixed_payoff σ fixedEve).ge⟩⟩

end

end MatrixMultiplicationTest
