/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.InstrumentValidity

/-!
# Tests for instrument validity in the local average treatment effect model

Independence, with exclusion and monotonicity for every unit, gives instrument validity. On a
fair coin, an instrument whose units are all compliers is valid, and one whose units are all
defiers is not.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open WantedExt.Economics.InstrumentValidityWanted
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.Causality.InstrumentValidity

-- Every-unit exclusion and monotonicity imply their almost-sure forms.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : PotentialOutcomes Ω) (𝒴 : Set ℝ) (h𝒴 : MeasurableSet 𝒴)
    (hY : ∀ (z d : Bool) (ω : Ω), M.outcome z d ω ∈ 𝒴) (h0 : 0 < μ (M.instrument ⁻¹' {true}))
    (h1 : μ (M.instrument ⁻¹' {true}) < 1) (hind : M.Independence μ) (hexcl : M.Exclusion)
    (hmono : M.Monotonicity) : (iv_validity Ω μ M 𝒴 h𝒴 hY h0 h1).1 :=
  (iv_validity Ω μ M 𝒴 h𝒴 hY h0 h1).2.2
    ⟨fun d => ae_of_all μ fun ω => (hexcl d ω).symm, hind, ae_of_all μ hmono⟩

/-- A fair coin. -/
def fairCoin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

theorem fairCoin_true : fairCoin {true} = 2⁻¹ := by
  simp [fairCoin]

theorem zero_lt_fairCoin_true : 0 < fairCoin (id ⁻¹' {true}) := by
  rw [Set.preimage_id, fairCoin_true]
  simp

theorem fairCoin_true_lt_one : fairCoin (id ⁻¹' {true}) < 1 := by
  rw [Set.preimage_id, fairCoin_true]
  exact ENNReal.inv_lt_one.2 (by norm_num)

/-- The instrument is the coin, every unit is a complier and every potential outcome is `0`. -/
def compliersOnly : PotentialOutcomes Bool where
  instrument := id
  treatment := fun z _ => z
  outcome := fun _ _ _ => 0
  measurable_instrument := measurable_id
  measurable_treatment := fun _ => measurable_const
  measurable_outcome := fun _ _ => measurable_const

/-- The instrument is the coin, every unit is a defier and every potential outcome is `0`. -/
def defiersOnly : PotentialOutcomes Bool where
  instrument := id
  treatment := fun z _ => !z
  outcome := fun _ _ _ => 0
  measurable_instrument := measurable_id
  measurable_treatment := fun _ => measurable_const
  measurable_outcome := fun _ _ => measurable_const

-- With only compliers the instrument is valid: the potential variables do not depend on the
-- unit, so they are independent of the coin.
example : (iv_validity Bool fairCoin compliersOnly Set.univ MeasurableSet.univ
    (fun _ _ _ => Set.mem_univ _) zero_lt_fairCoin_true fairCoin_true_lt_one).1 := by
  refine (iv_validity Bool fairCoin compliersOnly Set.univ MeasurableSet.univ
    (fun _ _ _ => Set.mem_univ _) zero_lt_fairCoin_true fairCoin_true_lt_one).2.2
    ⟨fun _ => ae_of_all _ fun _ => rfl, ?_, ae_of_all _ fun _ => Bool.false_le _⟩
  exact indepFun_const_right (μ := fairCoin) id (fun z : Bool => z, fun (_ _ : Bool) => (0 : ℝ))

-- With only defiers monotonicity fails at every unit, so the instrument is not valid.
example : ¬ (iv_validity Bool fairCoin defiersOnly Set.univ MeasurableSet.univ
    (fun _ _ _ => Set.mem_univ _) zero_lt_fairCoin_true fairCoin_true_lt_one).1 := by
  rw [(iv_validity Bool fairCoin defiersOnly Set.univ MeasurableSet.univ
    (fun _ _ _ => Set.mem_univ _) zero_lt_fairCoin_true fairCoin_true_lt_one).2]
  rintro ⟨-, -, hmono⟩
  have hfalse : ∀ᵐ _ ∂fairCoin, False := hmono.mono fun _ h => by
    simp only [defiersOnly] at h
    exact absurd h (by decide)
  exact IsProbabilityMeasure.ne_zero fairCoin
    (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse))

end MathlibExtTest.Probability.Causality.InstrumentValidity
