/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IntertemporalChoice.IncomeFluctuation

/-!
# Tests for the income fluctuation problem with capital income risk

Primitives exist (both laws uniform on $[1, 2]$, $\beta = 1/2$, $\gamma = 2$), expected discounted
utility is negative for every consumption plan, as the utility of consumption is negative and equals
$-\infty$ at zero, and the wealth accumulation equation computes one step.
-/

namespace DomainsTest.Economics.IntertemporalChoice.IncomeFluctuation

open MeasureTheory Domains.Economics.IntertemporalChoice.IncomeFluctuation
open scoped ENNReal

-- Primitives with $\beta = 1/2$, $\gamma = 2$, and returns and earnings uniform on $[1, 2]$, so
-- that $\underline R = \underline y = 1$ and $\bar y = 2$.
noncomputable def uniformPrimitives : Primitives where
  β := 1 / 2
  γ := 2
  returnLaw := volume.restrict (Set.Icc (1 : ℝ) 2)
  earningsLaw := volume.restrict (Set.Icc (1 : ℝ) 2)
  returnMin := 1
  earningsMin := 1
  earningsMax := 2
  β_pos := by norm_num
  β_lt_one := by norm_num
  one_lt_γ := by norm_num
  isProbabilityMeasure_returnLaw :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  returnLaw_ac := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  returnLaw_compl_Ici := by
    rw [Measure.restrict_apply measurableSet_Ici.compl]
    refine measure_mono_null (fun x hx => ?_) measure_empty
    exact absurd hx.2.1 hx.1
  returnMin_pos := by norm_num
  isProbabilityMeasure_earningsLaw :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  earningsLaw_ac := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  earningsLaw_compl_Icc := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  earningsMin_pos := by norm_num
  earningsLaw_Ioi_pos := fun ε hε => by
    rw [Measure.restrict_apply measurableSet_Ioi]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo (max 1 (2 - ε)) 2) fun x hx =>
      ⟨(le_max_right _ _).trans_lt hx.1, ((le_max_left _ _).trans_lt hx.1).le, hx.2.le⟩)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.2 (max_lt (by norm_num) (by linarith))

-- Every consumption plan has negative expected discounted utility: the date-zero term
-- $c_0^{1-\gamma}/(\gamma - 1)$ is positive, infinite when $c_0 \le 0$.
theorem negative_expectedUtility (P : Primitives) (c : ConsumptionPlan) :
    expectedUtility P (shockLaw P) c < 0 := by
  rw [expectedUtility_eq, EReal.neg_lt_zero, EReal.coe_ennreal_pos]
  set K : ℝ≥0∞ := ENNReal.ofReal (P.β ^ 0 / (P.γ - 1)) *
    ENNReal.ofReal (c.consumption 0 fun i : Fin 0 => i.elim0) ^ (1 - P.γ) with hK
  have hγ : 0 < P.γ - 1 := sub_pos.2 P.one_lt_γ
  have hK₁ : ENNReal.ofReal (P.β ^ 0 / (P.γ - 1)) ≠ 0 := by
    rw [pow_zero, ENNReal.ofReal_ne_zero_iff]
    positivity
  have hK₂ : ENNReal.ofReal (c.consumption 0 fun i : Fin 0 => i.elim0) ^ (1 - P.γ) ≠ 0 := by
    rcases eq_or_ne (ENNReal.ofReal (c.consumption 0 fun i : Fin 0 => i.elim0)) 0 with h | h
    · rw [h, ENNReal.zero_rpow_of_neg (by linarith)]
      exact ENNReal.top_ne_zero
    · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 h) ENNReal.ofReal_ne_top).ne'
  have hKpos : 0 < K := ENNReal.mul_pos hK₁ hK₂
  refine hKpos.trans_le ?_
  calc K = ∫⁻ _ω, K ∂Measure.infinitePi fun _ : ℕ => shockLaw P := by simp
    _ ≤ _ := by
      refine lintegral_mono fun ω => ?_
      have h0 : (fun i : Fin 0 => ω i) = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
      refine le_of_eq_of_le ?_ (le_tsum _ 0)
      simp only [hK, h0]

-- One step of the wealth accumulation equation: consuming half of wealth $4$ and receiving the
-- gross return $2$ and earnings $1$ gives wealth $2 \cdot (4 - 2) + 1 = 5$.
example : wealthUnder (fun a => a / 2) 4 (fun _ => (2, 1)) 1 = 5 := by
  rw [wealthUnder_succ, wealthUnder_zero]
  norm_num

-- The laws of a shock with and without earnings are probability measures.
example (P : Primitives) : IsProbabilityMeasure (shockLaw P) := inferInstance

example (P : Primitives) : IsProbabilityMeasure (shockLawWithoutEarnings P) := inferInstance

-- With the uniform primitives, the constant plan consuming `1` has negative expected discounted
-- utility.
example :
    expectedUtility uniformPrimitives (shockLaw uniformPrimitives)
      ⟨fun _ _ => 1, fun _ => measurable_const⟩ < 0 :=
  negative_expectedUtility uniformPrimitives _

end DomainsTest.Economics.IntertemporalChoice.IncomeFluctuation
