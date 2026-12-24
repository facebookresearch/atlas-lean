/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.RealExtremeCorrelationRanks
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The first rank-two extreme real correlation matrix

Three labels suffice, but two do not. The latter obstruction applies to every full-rank
two-by-two real correlation matrix, not just to the identity.
-/

namespace Matrix.RealElliptope.Examples

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev correlations (n : ℕ) := {C : Mat n | C.PosSemidef ∧ ∀ i, C i i = 1}
private def labels : Fin 3 → Sym2 (Fin 2) := ![s(0, 0), s(1, 1), s(0, 1)]
private noncomputable abbrev a : ℝ := (Real.sqrt 2)⁻¹
private noncomputable def G : Mat 3 := !![1, 0, a; 0, 1, a; a, a, 1]

private lemma covers : Function.Surjective labels := by
  intro p; induction p using Sym2.ind with
  | _ i j =>
    fin_cases i <;> fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨2, Sym2.eq_swap⟩
    · exact ⟨1, rfl⟩

example : G ∈ (correlations 3).extremePoints ℝ ∧ G.rank = 2 := by
  let V : Matrix (Fin 2) (Fin 3) ℝ := of fun i j ↦ pairVector (labels j) i
  obtain ⟨hx, hr⟩ := (extreme_rank_iff_and_pair_gram (n := 3) (r := 2) (by norm_num)).2
    labels covers
  have v : V = !![1, 0, a; 0, 1, a] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [V, pairVector, labels, Pi.single_apply, a]
  have prod : Vᵀ * V = G := by
    have aa : a * a = 1 / 2 := by
      dsimp only [a]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [v]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [G, Matrix.mul_apply, Fin.sum_univ_two, aa]
  change Vᵀ * V ∈ (correlations 3).extremePoints ℝ at hx
  change (Vᵀ * V).rank = 2 at hr; rw [prod] at hx hr; exact ⟨hx, hr⟩

private lemma no_two : ¬∃ C ∈ (correlations 2).extremePoints ℝ, C.rank = 2 := by
  intro h; have z := (extreme_rank_iff_and_pair_gram (n := 2) (r := 2) (by norm_num)).1.mp h
  norm_num at z

private noncomputable def H : Mat 2 := !![1, 3 / 5; 3 / 5, 1]

private lemma full : H.rank = 2 := by apply rank_of_det_ne_zero; rw [det_fin_two]; norm_num [H]

example : H ∈ correlations 2 ∧ H ≠ 1 ∧ H.rank = 2 ∧ H ∉ (correlations 2).extremePoints ℝ := by
  let W : Mat 2 := !![1, 3 / 5; 0, 4 / 5]
  have gram : Wᵀ * W = H := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [H, W, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨?_, ?_⟩, ?_, full, fun h ↦ no_two ⟨H, h, full⟩⟩
  · rw [← gram, ← conjTranspose_eq_transpose_of_trivial]; exact posSemidef_conjTranspose_mul_self W
  · intro i; fin_cases i <;> norm_num [H]
  · intro eq; have h := congrArg (fun X : Mat 2 ↦ X 0 1) eq; norm_num [H, Matrix.one_apply] at h

end Matrix.RealElliptope.Examples
