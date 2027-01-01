/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.WeightedJumps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# First moments for a count with unit input and removal at rate equal to the count

The drift is `1 - x`, even at zero where removal is disabled. Test the two branches of
the bound and the probability of selecting the second channel with a uniform mark.
-/

open Domains.Biology.SystemsBiology.WeightedJumps MeasureTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

noncomputable section

namespace DomainsTest.Biology.SystemsBiology.WeightedJumps

private def weight : Weights 1 := ⟨fun _ => 1, fun _ => le_rfl, 0, rfl⟩

private def chain : System 1 2 where
  network := ⟨![![0], ![1]], ![![1], ![0]]⟩
  propensity := fun j x => ![1, (x 0 : ℝ)] j
  propensity_nonneg := by intro j x; fin_cases j <;> simp
  propensity_eq_zero := by
    intro j x h
    have hx : ¬ (![![0], ![1]] : Fin 2 → State 1) j 0 ≤ x 0 := by
      intro hx
      exact h (fun i => by fin_cases i; exact hx)
    fin_cases j <;> simp at hx ⊢
    exact hx

private lemma drift_eq (x : State 1) : drift chain weight x = 1 - x 0 := by
  simp [drift, step, chain, weight, Fin.sum_univ_two,
    MathlibExt.Biology.Dynamics.StochasticCRNLLN.reactionVector, sub_eq_add_neg]

example (x : State 1) (t : ℝ) (ht : 0 ≤ t) :
    moment chain weight x 1 t ≤ ENNReal.ofReal ((x 0 : ℝ) + t) := by
  have hd (y : State 1) : drift chain weight y ≤ 1 + (-1) * W weight y := by
    rw [drift_eq, neg_one_mul, ← sub_eq_add_neg]
    simp [W, weight]
  simpa [W, weight] using firstMoment chain weight 1 (-1) zero_lt_one hd x t ht

example (x : State 1) : moment chain weight x 1 0 ≤ ENNReal.ofReal (x 0) := by
  have hd (y : State 1) : drift chain weight y ≤ 1 + 0 * W weight y := by simp [drift_eq]
  simpa [W, weight] using firstMoment chain weight 1 0 zero_lt_one hd x 0 le_rfl

example (x : State 1) (t : ℝ) (ht : 0 ≤ t) :
    moment chain weight x 1 t ≤ ENNReal.ofReal ((x 0 : ℝ) * Real.exp t + (Real.exp t - 1)) := by
  have hd (y : State 1) : drift chain weight y ≤ 1 + 1 * W weight y := by
    rw [drift_eq, one_mul]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (W_nonneg _ _))
  simpa [W, weight] using firstMoment chain weight 1 1 zero_lt_one hd x t ht

example : volume.restrict (Set.Icc (0 : ℝ) 1) (markInterval chain ![2] 1) =
    ENNReal.ofReal (2 / 3) := by
  have h : 0 < chain.totalRate ![2] := by
    norm_num [StochasticCRN.totalRate, chain, Fin.sum_univ_two]
  rw [(markInterval_law chain _ h).2]
  norm_num [StochasticCRN.reactionPMF, StochasticCRN.totalRate, chain, Fin.sum_univ_two]

-- The affine condition alone also rules out the path's fallback value after explosion.
example {d r : ℕ} (N : System d r) (l : Weights d) (A a : ℝ) (hA : 0 < A)
    (hd : ∀ y, drift N l y ≤ A + a * W l y) (x : State d) :
    ∀ᵐ ω ∂N.inputMeasure, Filter.Tendsto (N.jumpTime x ω) Filter.atTop Filter.atTop := by
  refine N.ae_tendsto_jumpTime_atTop_of_coercive (fun y => ⟨W l y, W_nonneg l y⟩)
    (le_max_right a 0) hA.le ?_ (sum_le_W l) x
  intro y
  change N.generator (W l) y ≤ max a 0 * W l y + A
  rw [generator_W, add_comm]
  exact (hd y).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (W_nonneg l y)) A)

-- The lower integral estimate gives genuine integrability with no moment premise.
example {d r : ℕ} (N : System d r) (l : Weights d) (A a : ℝ) (hA : 0 < A)
    (hd : ∀ y, drift N l y ≤ A + a * W l y) (x : State d) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => W l (N.path x ω t)) N.inputMeasure := by
  have hm : Measurable (fun ω => W l (N.path x ω t)) :=
    (measurable_of_countable (W l)).comp (JumpHold.measurable_path N.holdRate x t)
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => W_nonneg l (N.path x ω t))).mp
  have h := (firstMoment N l A a hA hd x t ht).trans_lt ENNReal.ofReal_lt_top
  simpa only [moment, pow_one] using h.ne

end DomainsTest.Biology.SystemsBiology.WeightedJumps
