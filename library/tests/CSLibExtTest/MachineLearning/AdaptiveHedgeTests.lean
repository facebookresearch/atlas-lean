/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.AdaptiveHedge

/-!
# Tests for AdaHedge

Two experts whose losses alternate, `(0, 1)` in the even rounds and `(1, 0)` in the odd ones.

* Round `0` follows the two leaders with weights `(1/2, 1/2)`; its mixability gap is `1/2`.
* Round `1` uses the learning rate `log 2 / (1/2) = 2 log 2` and plays the weights `(4/5, 1/5)`;
  after these two rounds the regret is `1/2 + 4/5 - 1 = 3/10`.
* The losses `3 ℓ_t(k) + t` give the same weights.
* The losses lie in `[0, 1]`, so the regret after `T` rounds is at most `√(T log 2) + 2`.
-/

namespace CSLibExtTest.MachineLearning.AdaptiveHedge

open Cslib.MachineLearning.AdaptiveHedge Finset Real

/-- Losses `(0, 1)` in the even rounds and `(1, 0)` in the odd ones. -/
noncomputable def alternating (t : ℕ) : Fin 2 → ℝ := ![(t % 2 : ℕ), 1 - (t % 2 : ℕ)]

theorem inf'_fin_two (f : Fin 2 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (f 1) :=
  le_antisymm (le_min (inf'_le _ (mem_univ 0)) (inf'_le _ (mem_univ 1)))
    (le_inf' _ _ fun k _ => by fin_cases k <;> simp)

theorem cumLoss_one (k : Fin 2) : cumLoss alternating 1 k = ![0, 1] k := by
  fin_cases k <;> simp [cumLoss, alternating]

theorem cumGap_one : cumGap alternating 1 = 1 / 2 := by
  have h0 : ∀ k, cumLoss alternating 0 k = 0 := fun k => by simp [cumLoss]
  have hb0 : bestLoss alternating 0 = 0 := by simp [bestLoss, h0]
  have hb1 : bestLoss alternating 1 = 0 := by
    simp only [bestLoss, inf'_fin_two, cumLoss_one]
    norm_num
  have hw : ∀ k, weights alternating 0 0 k = 1 / 2 := fun k => by
    simp only [weights, ↓reduceIte, h0, hb0]
    norm_num
  change 0 + (hedgeLoss alternating 0 0 - mixLoss alternating 0 0) = 1 / 2
  simp only [hedgeLoss, mixLoss, ↓reduceIte, hw, hb0, hb1, Fin.sum_univ_two, alternating]
  norm_num

theorem exp_two_log_two : exp (-(log 2 * 2)) = 1 / 4 := by
  have h : -(log 2 * 2) = -(log 2 + log 2) := by ring
  rw [h, exp_neg, exp_add, exp_log (by norm_num)]
  norm_num

-- Round `1` plays the weights `(4/5, 1/5)`.
theorem weights_one : weights alternating (cumGap alternating 1) 1 = ![4 / 5, 1 / 5] := by
  funext k
  rw [cumGap_one]
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [weights, hne, ↓reduceIte, cumLoss_one, Fin.sum_univ_two, Nat.cast_ofNat]
  fin_cases k <;> simp <;> rw [exp_two_log_two] <;> norm_num

-- After two rounds the regret is `3/10`.
example : ∑ t ∈ range 2, hedgeLoss alternating (cumGap alternating t) t -
    bestLoss alternating 2 = 3 / 10 := by
  have h0 : hedgeLoss alternating (cumGap alternating 0) 0 = 1 / 2 := by
    have := cumGap_one
    change 0 + (hedgeLoss alternating 0 0 - mixLoss alternating 0 0) = 1 / 2 at this
    have hm : mixLoss alternating 0 0 = 0 := by
      simp [mixLoss, bestLoss, inf'_fin_two, cumLoss, alternating]
    change hedgeLoss alternating 0 0 = 1 / 2
    linarith
  have h1 : hedgeLoss alternating (cumGap alternating 1) 1 = 4 / 5 := by
    simp only [hedgeLoss, weights_one, Fin.sum_univ_two, alternating]
    norm_num
  have h2 : bestLoss alternating 2 = 1 := by
    simp only [bestLoss, inf'_fin_two]
    simp [cumLoss, sum_range_succ, alternating]
    norm_num
  simp only [sum_range_succ, sum_range_zero, h0, h1, h2]
  norm_num

-- The losses `3 ℓ_t(k) + t` give the same weights.
example : weights (fun s k => 3 * alternating s k + s)
    (cumGap (fun s k => 3 * alternating s k + s) 1) 1 = ![4 / 5, 1 / 5] := by
  rw [(weights_affine_adaHedge alternating (fun s => (s : ℝ)) (by norm_num) 1).1, weights_one]

-- Losses in `[0, 1]`: the regret after `T` rounds is at most `√(T log 2) + 2`.
example (T : ℕ) : ∑ t ∈ range T, hedgeLoss alternating (cumGap alternating t) t -
    bestLoss alternating T ≤ √(T * log 2) + 2 := by
  have h := (regret_le_adaHedge alternating T).2.2 fun t _ k => by
    have : t % 2 = 0 ∨ t % 2 = 1 := Nat.mod_two_eq_zero_or_one t
    fin_cases k <;> rcases this with h | h <;> simp [alternating, h]
  simpa using h

end CSLibExtTest.MachineLearning.AdaptiveHedge
