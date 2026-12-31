/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Causality.InstrumentValidityImplication
import Mathlib.MeasureTheory.Measure.Prod

/-! # A mixture of response types, a zero first stage and a negative control -/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Causality
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open WantedExt.Economics.InstrumentValidityWanted

namespace MathlibExtTest.Probability.Causality.InstrumentValidityImplication

/-- The first type bit indicates compliance. For a complier the second bit picks
the treatment giving outcome one. Other units keep their treatment and outcome. -/
private noncomputable def mixture : PotentialOutcomes (Bool × Bool × Bool) where
  instrument := Prod.fst
  treatment := fun z ω => if ω.2.1 then z else ω.2.2
  outcome := fun _ d ω => if ω.2.1 then if ω.2.2 = d then 1 else 0 else 1
  measurable_instrument := measurable_fst
  measurable_treatment := fun _ => measurable_of_countable _
  measurable_outcome := fun _ _ => measurable_of_countable _

-- An arbitrary law on always-takers, never-takers and two distinct complier types.
-- At outcome one, the differences recover their separate, unnormalized complier masses.
example (μ : Measure Bool) (ν : Measure (Bool × Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h0 : 0 < μ {true}) (h1 : μ {true} < 1) :
    let p (z d : Bool) := ((μ.prod ν)[|mixture.instrument ⁻¹' {z}]).real
      {ω | mixture.observedOutcome ω ∈ ({1} : Set ℝ) ∧ mixture.observedTreatment ω = d}
    p true true - p false true = ν.real {(true, true)} ∧
      p false false - p true false = ν.real {(true, false)} := by
  have ha : (μ.prod ν) (mixture.instrument ⁻¹' {true}) = μ {true} := by
    change (μ.prod ν) (Prod.fst ⁻¹' {true}) = _
    rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have hp : 0 < (μ.prod ν) (mixture.instrument ⁻¹' {true}) := by rwa [ha]
  have hl : (μ.prod ν) (mixture.instrument ⁻¹' {true}) < 1 := by rwa [ha]
  have hv : (iv_validity _ (μ.prod ν) mixture Set.univ MeasurableSet.univ
      (fun _ _ _ => Set.mem_univ _) hp hl).1 := by
    refine (iv_validity _ (μ.prod ν) mixture Set.univ MeasurableSet.univ
      (fun _ _ _ => Set.mem_univ _) hp hl).2.mpr
      ⟨fun _ => ae_of_all _ fun _ => rfl, ?_, ae_of_all _ fun ω => ?_⟩
    · let f (x : Bool × Bool) := (fun z : Bool => if x.1 then z else x.2,
        fun (_ d : Bool) => if x.1 then if x.2 = d then (1 : ℝ) else 0 else 1)
      exact indepFun_prod (μ := μ) (ν := ν) (X := id) (Y := f)
        measurable_id (measurable_of_countable _)
    · cases h : ω.2.1 <;> simp [mixture, h]
  have hm (d : Bool) : (μ.prod ν).real
      {ω | mixture.outcome false d ω ∈ ({1} : Set ℝ) ∧
        mixture.treatment false ω < mixture.treatment true ω} = ν.real {(true, d)} := by
    have he : {ω | mixture.outcome false d ω ∈ ({1} : Set ℝ) ∧
        mixture.treatment false ω < mixture.treatment true ω} =
        (Set.univ : Set Bool) ×ˢ {(true, d)} := by
      ext ⟨z, x, y⟩
      cases x <;> cases y <;> cases d <;> simp [mixture]
    rw [he, measureReal_prod_prod, probReal_univ, one_mul]
  have h := testable_implication_of_instrument_validity (M := mixture) (𝒴 := Set.univ)
    (h𝒴 := MeasurableSet.univ) (hY := fun _ _ _ => Set.mem_univ _) (h0 := hp) (h1 := hl)
    hv (measurableSet_singleton (1 : ℝ))
  exact ⟨h.1.trans (hm true), h.2.1.trans (hm false)⟩

-- With no change of treatment almost surely, both subdistributions match across arms.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : PotentialOutcomes Ω} {𝒴 B : Set ℝ} {h𝒴 : MeasurableSet 𝒴}
    {hY : ∀ z d ω, M.outcome z d ω ∈ 𝒴}
    {h0 : 0 < μ (M.instrument ⁻¹' {true})} {h1 : μ (M.instrument ⁻¹' {true}) < 1}
    (hv : (iv_validity Ω μ M 𝒴 h𝒴 hY h0 h1).1) (hB : MeasurableSet B)
    (hsame : ∀ᵐ ω ∂μ, M.treatment false ω = M.treatment true ω) :
    let p (z d : Bool) := (μ[|M.instrument ⁻¹' {z}]).real
      {ω | M.observedOutcome ω ∈ B ∧ M.observedTreatment ω = d}
    ∀ d, p true d = p false d := by
  have zero (d : Bool) : μ.real
      {ω | M.outcome false d ω ∈ B ∧ M.treatment false ω < M.treatment true ω} = 0 := by
    rw [← measureReal_empty (μ := μ)]
    apply measureReal_congr
    filter_upwards [hsame] with ω hω
    simp [hω]
  have h := testable_implication_of_instrument_validity (M := M) (𝒴 := 𝒴)
    (h𝒴 := h𝒴) (hY := hY) (h0 := h0) (h1 := h1) hv hB
  intro p d
  cases d
  · exact (sub_eq_zero.mp (h.2.1.trans (zero false))).symm
  · exact sub_eq_zero.mp (h.1.trans (zero true))

-- If everyone defies assignment, D = !Z. For the whole outcome space both signs reverse.
example (μ : Measure Bool) [IsProbabilityMeasure μ] (hz : ∀ z, μ {z} ≠ 0) :
    let p (z d : Bool) := (μ[|{z}]).real {ω | (!ω) = d}
    p true true - p false true = -1 ∧ p false false - p true false = -1 := by
  intro p
  have hp (z d : Bool) : p z d = if z = d then 0 else 1 := by
    dsimp only [p]
    rw [measureReal_def, cond_apply (measurableSet_singleton z)]
    by_cases h : z = d
    · subst d
      simp
    · have he : ({z} : Set Bool) ∩ {ω | (!ω) = d} = {z} := by
        ext ω
        cases z <;> cases d <;> cases ω <;> simp_all
      rw [he, ENNReal.inv_mul_cancel (hz z) (measure_ne_top μ _),
        ENNReal.toReal_one, ite_eq_right h]
  simp [hp]

end MathlibExtTest.Probability.Causality.InstrumentValidityImplication
