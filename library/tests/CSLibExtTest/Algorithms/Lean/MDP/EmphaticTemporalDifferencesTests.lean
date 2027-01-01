/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.EmphaticTemporalDifferences
import Mathlib.Tactic

/-!
# Tests for emphatic temporal differences

Two states; under the target policy both states move to the second state; the behaviour weights
are `d = (1/2, 1/2)`, the feature is `φ = (1, 2)` and `β = γ = 9/10`.

* With the weights `d`, the matrix of the expected update is `A = (5 - 6γ)/2 = -1/5`, so every
  step multiplies the distance to a solution of `A w = b` by `1 + α/5 > 1`: the update diverges.
* The emphasis is `f = (1/2, 19/2)` and `κ = 1/19`, so `γ² (1 - κ) = 729/950 < 9/10 = β`. With
  the weights `f`, `A = 5/2 + γ = 17/5`, above the lower bound `(1 - ρ) ‖Φ‖_f² = 231/100` for
  `ρ = 47/50`.
* For the reward `(1, 0)`, with value `(1, 0)`, the emphatic temporal-difference solution is
  `w = 5/34`, with squared error `2741/2312`, and the error bound holds against the best
  approximation `(1/77) φ`, with squared error `38/77`.
* Starting the follow-on recursion from `m₀ = d`, `m₁ = (1/2, 7/5)`, and the distance to `f`
  goes from `9` to `81/10 = β · 9`: the bound of the third item of the second theorem is attained.
-/

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Matrix Finset

namespace CSLibExtTest.Algorithms.Lean.MDP.EmphaticTemporalDifferencesTests

/-- From either state, move to the second state. -/
noncomputable def toSecond : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]

theorem toSecond_mem : toSecond ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> try fin_cases j
  all_goals simp [toSecond, Fin.sum_univ_two]

theorem toSecond_mulVec (v : Fin 2 → ℝ) : toSecond *ᵥ v = ![v 1, v 1] := by
  ext s
  fin_cases s <;> simp [toSecond, mulVec, dotProduct, Fin.sum_univ_two]

/-- The behaviour weights. -/
noncomputable def beh : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The emphasis for `β = 9/10`. -/
noncomputable def emph : Fin 2 → ℝ := ![1 / 2, 19 / 2]

/-- The feature `(1, 2)`. -/
noncomputable def feat : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]

theorem feat_mulVec (w : Fin 1 → ℝ) : feat *ᵥ w = ![w 0, 2 * w 0] := by
  ext s
  fin_cases s <;> simp [feat, mulVec, dotProduct]

theorem beh_pos (s : Fin 2) : 0 < beh s := by fin_cases s <;> norm_num [beh]

theorem emph_eq (t : Fin 2) : emph t = beh t + 9 / 10 * ∑ s, toSecond s t * emph s := by
  fin_cases t <;> norm_num [emph, beh, toSecond, Fin.sum_univ_two]

theorem kappa_le (s : Fin 2) : 1 / 19 * emph s ≤ beh s := by
  fin_cases s <;> norm_num [emph, beh]

theorem feat_gram (w x : Fin 2 → ℝ) :
    (featᵀ * diagonal w) *ᵥ x = ![w 0 * x 0 + 2 * (w 1 * x 1)] := by
  have hd : diagonal w *ᵥ x = ![w 0 * x 0, w 1 * x 1] := by
    ext s
    fin_cases s <;> simp [mulVec_diagonal]
  rw [← mulVec_mulVec, hd]
  ext i
  fin_cases i
  simp [feat, mulVec, dotProduct, Fin.sum_univ_two]

/-- The matrix of the expected update for the weights `w`. -/
noncomputable def keyMat (w : Fin 2 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  featᵀ * diagonal w * (1 - (9 / 10 : ℝ) • toSecond) * feat

-- The entry of the matrix of the expected update for weights `w` and one feature.
theorem keyMat_apply (w : Fin 2 → ℝ) :
    keyMat w 0 0 = w 0 * (1 - 9 / 10 * 2) + 2 * w 1 * (2 - 9 / 10 * 2) := by
  simp [keyMat, feat, toSecond, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  ring

/-! ### Behaviour weights: divergence -/

-- With the behaviour weights, `A = -1/5`, and each step multiplies the distance to a solution by
-- `1 + α/5`.
example (α : ℝ) (b w θ : Fin 1 → ℝ) (hw : keyMat beh *ᵥ w = b) :
    keyMat beh 0 0 = -1 / 5 ∧
    θ + α • (b - keyMat beh *ᵥ θ) - w = (1 + α / 5) • (θ - w) := by
  have hA : keyMat beh 0 0 = -1 / 5 := by
    rw [keyMat_apply]
    norm_num [beh]
  refine ⟨hA, ?_⟩
  rw [← hw]
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    Fin.sum_univ_one, hA]
  ring

/-! ### Emphatic weights: stability -/

-- `γ² (1 - κ) < β`, `A = 17/5`, and the lower bound of the key matrix for `ρ = 47/50`.
example :
    (9 / 10 : ℝ) ^ 2 * (1 - 1 / 19) < 9 / 10 ∧
    keyMat emph 0 0 = 17 / 5 ∧
    (1 - 47 / 50 : ℝ) * ∑ s, emph s * (feat *ᵥ ![1]) s ^ 2 = 231 / 100 ∧
    (1 - 47 / 50 : ℝ) * ∑ s, emph s * (feat *ᵥ ![1]) s ^ 2 ≤
      ![1] ⬝ᵥ (keyMat emph *ᵥ ![1]) := by
  have hbound := (emphaticTD_key_matrix_stability toSecond_mem (γ := 9 / 10) (by norm_num)
    (by norm_num) beh_pos emph_eq kappa_le feat).1 (47 / 50) (by norm_num) (by norm_num) ![1]
  refine ⟨by norm_num, ?_, ?_, hbound⟩
  · rw [keyMat_apply]
    norm_num [emph]
  · rw [feat_mulVec]
    norm_num [emph, Fin.sum_univ_two]

/-! ### The emphatic temporal-difference solution -/

theorem value_eq :
    mrpValue toSecond toSecond_mem (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num) ![1, 0] =
      ![1, 0] :=
  (eq_mrpValue toSecond_mem _ _ fun s => by
    fin_cases s <;> simp [toSecond, Fin.sum_univ_two]).symm

-- For the reward `(1, 0)` the emphatic solution is `5/34`, and the error bound of the first
-- theorem holds against `θ = 1/77`, with the squared errors `2741/2312` and `38/77`.
example :
    (featᵀ * diagonal emph) *ᵥ (![1, 0] + (9 / 10 : ℝ) • (toSecond *ᵥ (feat *ᵥ ![5 / 34])) -
      feat *ᵥ ![5 / 34]) = 0 ∧
    ∑ s, emph s * (![1, 0] s - (feat *ᵥ ![5 / 34]) s) ^ 2 = 2741 / 2312 ∧
    ∑ s, emph s * (![1, 0] s - (feat *ᵥ ![1 / 77]) s) ^ 2 = 38 / 77 ∧
    (9 / 10 - (9 / 10 : ℝ) ^ 2 * (1 - 1 / 19)) * (2741 / 2312) ≤ 9 / 10 * (38 / 77) := by
  have htd : (featᵀ * diagonal emph) *ᵥ (![1, 0] + (9 / 10 : ℝ) • (toSecond *ᵥ
      (feat *ᵥ ![5 / 34])) - feat *ᵥ ![5 / 34]) = 0 := by
    rw [feat_gram, feat_mulVec, toSecond_mulVec]
    ext i
    fin_cases i
    norm_num [emph]
  have hbound := ((emphaticTD_contraction_error_bound toSecond_mem (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) beh_pos emph_eq kappa_le).2.2.2 (by norm_num) feat ![1, 0]).2.2
    ![5 / 34] htd ![1 / 77]
  rw [value_eq] at hbound
  have e1 : ∑ s, emph s * (![1, 0] s - (feat *ᵥ ![5 / 34]) s) ^ 2 = 2741 / 2312 := by
    rw [feat_mulVec]
    norm_num [emph, Fin.sum_univ_two]
  have e2 : ∑ s, emph s * (![1, 0] s - (feat *ᵥ ![1 / 77]) s) ^ 2 = 38 / 77 := by
    rw [feat_mulVec]
    norm_num [emph, Fin.sum_univ_two]
  rw [e1, e2] at hbound
  exact ⟨htd, e1, e2, hbound⟩

/-! ### The follow-on recursion -/

-- From `m₀ = d`, one step of the recursion gives `(1/2, 7/5)`, and the bound is attained.
example (m : ℕ → Fin 2 → ℝ) (h0 : m 0 = beh)
    (hm : ∀ t s, m (t + 1) s = beh s + 9 / 10 * ∑ x, toSecond x s * m t x) :
    m 1 = ![1 / 2, 7 / 5] ∧ ∑ s, |m 0 s - emph s| = 9 ∧ ∑ s, |m 1 s - emph s| = 81 / 10 ∧
      ∑ s, |m 1 s - emph s| ≤ (9 / 10) ^ 1 * ∑ s, |m 0 s - emph s| := by
  have h1 : m 1 = ![1 / 2, 7 / 5] := by
    ext s
    rw [hm 0 s, h0]
    fin_cases s <;> norm_num [beh, toSecond, Fin.sum_univ_two]
  have hb := (emphaticTD_key_matrix_stability toSecond_mem (γ := 9 / 10) (by norm_num)
    (by norm_num) beh_pos emph_eq kappa_le feat).2.2 m hm 1
  refine ⟨h1, ?_, ?_, hb⟩
  · rw [h0]
    norm_num [beh, emph, Fin.sum_univ_two, abs_of_neg]
  · rw [h1]
    norm_num [emph, Fin.sum_univ_two, abs_of_neg]

end CSLibExtTest.Algorithms.Lean.MDP.EmphaticTemporalDifferencesTests
