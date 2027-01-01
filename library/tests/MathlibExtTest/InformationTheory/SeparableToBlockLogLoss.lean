/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SeparableToBlockLogLoss
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

open InformationTheory
open scoped BigOperators ENNReal

private abbrev W := Fin 2 → Bool
private def repeatBit (b : Bool) : W := fun _ => b

private noncomputable def repeated : PMF W :=
  (PMF.uniformFintype Bool).map repeatBit

private theorem repeated_marginal (i : Fin 2) :
    repeated.map (fun x => x i) = PMF.uniformFintype Bool := by
  rw [repeated, PMF.map_comp]
  exact PMF.map_id _

private theorem half_bit : surprisal (1 / 2 : ℝ≥0∞) = 1 := by
  have h : ((1 / 2 : ℝ≥0∞)).toReal = (2 : ℝ)⁻¹ := by norm_num
  rw [surprisal_of_ne_zero (by norm_num), h, Real.logb_inv,
    Real.logb_self_eq_one one_lt_two]
  norm_num

-- The original correlated report rules out 01. Its converted report assigns
-- 1/4 to EVERY word and incurs one bit per symbol, including on 01.
example :
    repeated ![false, true] = 0 ∧
      ∃ R : PMF W, (∀ x, R x = 1 / 4) ∧
        ∀ x, surprisal (R x) / 2 = 1 := by
  classical
  constructor
  · have hne (b : Bool) : (![false, true] : W) ≠ repeatBit b := by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      cases b <;> simp [repeatBit] at h0 h1
    simp [repeated, PMF.map_apply, tsum_fintype, hne]
  · obtain ⟨S, hm, _, hL, _, _⟩ := separable_to_block_log_loss (M := Unit) (n := 2)
      (by decide) (fun _ => repeated)
    refine ⟨S (), ?_, ?_⟩
    · intro x
      have h := hm () x
      rw [Fin.prod_univ_two] at h
      norm_num [repeated_marginal, PMF.uniformFintype_apply] at h ⊢
      rw [h,←pow_two,←ENNReal.inv_pow];norm_num
    · intro x
      have h := hL () x
      have huv (i : Fin 2) :
          (repeated.map (fun w => w i)) (x i) = (1 / 2 : ℝ≥0∞) := by
        rw [repeated_marginal]
        norm_num [PMF.uniformFintype_apply]
      have hb : surprisal (2:ℝ≥0∞)⁻¹ = 1 := by simpa only [one_div] using half_bit
      norm_num [Fin.sum_univ_two,huv,hb] at h ⊢
      simpa [ENNReal.div_self (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num)] using h

-- A genuinely impossible marginal symbol must still have infinite normalized
-- loss; it must not turn into zero by taking a totalized real logarithm.
example :
    ∃ R : PMF W, R ![true, false] = 0 ∧
      surprisal (R ![true, false]) / 2 = ⊤ := by
  classical
  obtain ⟨S, hm, _, _, _, _⟩ := separable_to_block_log_loss (M := Unit) (n := 2)
    (by decide) (fun _ => PMF.pure (repeatBit false))
  have hz : S () ![true, false] = 0 := by
    have h := hm () (![true, false] : W)
    simpa [Fin.prod_univ_two, PMF.pure_map, PMF.pure_apply, repeatBit] using h
  refine ⟨S (), hz, ?_⟩
  rw [hz, surprisal_zero, ENNReal.top_div_of_ne_top (by norm_num)]
