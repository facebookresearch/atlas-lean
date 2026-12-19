/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
import Domains.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem.Markov

/-! Tests for the non-equilibrium Poisson random field: values of the kernel `π_γ` and of the two
identities behind the two forms of the limit; the conditioned fixation-time distribution
function on toy processes, including one where conditioning on fixation changes the value, and
its value `0` from the start `0`; non-vacuity witnesses for `WrightFisherStart` (the neutral
realization from every starting point, and the processes frozen at `0` and at `1` for every
selection coefficient) and for the hypotheses of the limit theorem `tendsto_expectedField`; the
total mass `M ν t` of the arrival intensity, which charges no arrival after `t`, and the time
shift in the random field; the mean number of arrivals `M ν t` from Campbell's formula; and
members of the classes `𝓕₀` and `𝓕 \ 𝓕₀`. -/

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal unitInterval

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum

open Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
open MathlibExt.Biology.PopulationGenetics.Diffusion
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralWrightFisherRaw
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem

/-! ### The kernel `π_γ` -/

/-- `π_0(1/2) = 4`. -/
example : afsKernel 0 (1 / 2) = 4 := by
  rw [afsKernel_zero]
  norm_num

/-- `π_1(1/2) = 4 (1 - e^{-1})`, from the selected branch of the definition. -/
example : afsKernel 1 (1 / 2) = 4 * (1 - exp (-1)) := by
  rw [afsKernel_of_ne_zero one_ne_zero]
  norm_num
  ring

/-- Junk value: at `y = 1` the neutral branch `2 / y` gives `2`, while the selected branch
divides by `0` and gives `0`. -/
example : afsKernel 0 1 = 2 ∧ afsKernel 1 1 = 0 := by
  constructor
  · rw [afsKernel_zero]; norm_num
  · rw [afsKernel_of_ne_zero one_ne_zero]; simp

/-- `π_{-2}(1/4) > 0`: the kernel is positive on `(0, 1)` for negative selection too. -/
example : 0 < afsKernel (-2) (1 / 4) := afsKernel_pos (-2) ⟨by norm_num, by norm_num⟩

/-- `ω_1 π_1(1/2) / q_1(1/2) = π_0(1/2) / (1/2) = 8`. -/
example : kimuraSlope 1 * afsKernel 1 (1 / 2) / kimuraFixation 1 (1 - 1 / 2) = 8 := by
  rw [kimuraSlope_mul_afsKernel_div_kimuraFixation 1 ⟨by norm_num, by norm_num⟩,
    afsKernel_zero]
  norm_num

/-- `ν ω_0 π_0(1/4) = prfDensity (2ν) 0 (1/4)` at `ν = 2`: both are `16`. -/
example : 2 * kimuraSlope 0 * afsKernel 0 (1 / 4) = 16 ∧ prfDensity (2 * 2) 0 (1 / 4) = 16 := by
  refine ⟨?_, ?_⟩
  · rw [afsKernel_zero]; simp [kimuraSlope]; norm_num
  · rw [← mul_kimuraSlope_mul_afsKernel 2 0 (by norm_num), afsKernel_zero]
    simp [kimuraSlope]; norm_num

/-! ### The conditioned fixation-time distribution function on toy processes -/

/-- A path that is fixed from time `0` on: `ℙ*(τ₁ ≤ t) = 1` for every `t`. -/
example (t : ℝ≥0) :
    conditionedFixationCDF (Measure.dirac ()) (fun _ _ => (1 : ℝ)) t = 1 := by
  have h0 : ∀ ω : Unit, hittingAfter (fun (_ : ℝ≥0) (_ : Unit) => (1 : ℝ)) {1} 0 ω = 0 :=
    fun ω => by
      have h := hittingAfter_le_of_mem (u := fun (_ : ℝ≥0) (_ : Unit) => (1 : ℝ))
        (s := {1}) (n := 0) (ω := ω) (le_refl (0 : ℝ≥0)) rfl
      exact le_antisymm h (le_hittingAfter ω)
  have hA : {ω : Unit | hittingAfter (fun (_ : ℝ≥0) (_ : Unit) => (1 : ℝ)) {1} 0 ω ≤ t} = univ :=
    eq_univ_of_forall fun ω => by
      change hittingAfter (fun (_ : ℝ≥0) (_ : Unit) => (1 : ℝ)) {1} 0 ω ≤ t
      rw [h0]
      exact_mod_cast (zero_le : (0 : ℝ≥0) ≤ t)
  have hs : {ω : Unit | hittingAfter (fun (_ : ℝ≥0) (_ : Unit) => (1 : ℝ)) {1} 0 ω ≠ ⊤} = univ :=
    eq_univ_of_forall fun ω => by simp [h0]
  rw [conditionedFixationCDF, hA, hs, cond_univ]
  simp

/-- A path that never fixes: conditioning on the empty event `τ₁ ≠ ⊤` gives the zero measure, so
the value is `0`. -/
example (t : ℝ≥0) :
    conditionedFixationCDF (Measure.dirac ()) (fun _ _ => (0 : ℝ)) t = 0 := by
  have h : ∀ ω : Unit, hittingAfter (fun (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) {1} 0 ω = ⊤ :=
    fun ω => hittingAfter_eq_top_iff.2 fun _ _ => by simp
  simp [conditionedFixationCDF, h]

/-- Two equally likely sample points. -/
noncomputable def twoPoints : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

/-- A path at `1` from time `1` on (`true`) and a path at `0` (`false`). -/
noncomputable def twoPaths (t : ℝ≥0) (b : Bool) : ℝ := if b = true ∧ 1 ≤ t then 1 else 0

/-- The first path is first at `1` at time `1`. -/
theorem hittingAfter_twoPaths_true : hittingAfter twoPaths {1} 0 true = (1 : ℝ≥0) := by
  have hset : {i : ℝ≥0 | 0 ≤ i ∧ twoPaths i true ∈ ({1} : Set ℝ)} = Ici 1 := by
    ext i
    by_cases h : 1 ≤ i <;> simp [twoPaths, h]
  have hex : ∃ j, 0 ≤ j ∧ twoPaths j true ∈ ({1} : Set ℝ) := ⟨1, zero_le, by simp [twoPaths]⟩
  simp only [hittingAfter, hex, ↓reduceIte, hset, csInf_Ici]

/-- The second path is never at `1`. -/
theorem hittingAfter_twoPaths_false : hittingAfter twoPaths {1} 0 false = ⊤ :=
  hittingAfter_eq_top_iff.2 fun _ _ => by simp [twoPaths]

/-- With two equally likely paths, one fixed at time `1` and one lost, the unconditioned
probability of `τ₁ ≤ 2` is `1 / 2`, while conditioned on fixation only the first counts and
`ℙ*(τ₁ ≤ 2) = 1`. -/
example : twoPoints.real {b | hittingAfter twoPaths {1} 0 b ≤ (2 : ℝ≥0)} = 1 / 2 ∧
    conditionedFixationCDF twoPoints twoPaths 2 = 1 := by
  have hA : {b | hittingAfter twoPaths {1} 0 b ≤ (2 : ℝ≥0)} = {true} := by
    ext b
    cases b
    · simp [hittingAfter_twoPaths_false]
    · simp only [mem_ofPred_eq, hittingAfter_twoPaths_true, mem_singleton_iff, iff_true]
      exact_mod_cast (one_le_two : (1 : ℝ≥0) ≤ 2)
  have hs : {b | hittingAfter twoPaths {1} 0 b ≠ ⊤} = {true} := by
    ext b
    cases b <;> simp [hittingAfter_twoPaths_false, hittingAfter_twoPaths_true]
  have htrue : twoPoints {true} = (2 : ℝ≥0∞)⁻¹ := by
    simp [twoPoints]
  refine ⟨?_, ?_⟩
  · rw [hA, measureReal_def, htrue]
    simp
  · rw [conditionedFixationCDF, hA, hs, measureReal_def,
      cond_apply_self (by rw [htrue]; simp) (by rw [htrue]; simp)]
    simp

/-! ### Wright–Fisher diffusions started at a point: non-vacuity witnesses -/

/-- The process frozen at a boundary point `c ∈ {0, 1}` solves the Wright–Fisher martingale
problem for every selection coefficient `γ`, filtration and measure, because the generator
vanishes at `0` and `1`. -/
theorem isWrightFisherSolution_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {c : ℝ}
    (hc : c = 0 ∨ c = 1) (γ : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) :
    IsWrightFisherSolution γ ℱ μ (fun _ _ => c) := by
  have hgen : ∀ f : ℝ → ℝ, generator γ f c = 0 := fun f => by
    rcases hc with rfl | rfl <;> simp [generator]
  refine ⟨fun _ _ => ?_, fun _ => continuous_const, stronglyAdapted_const ℱ _, fun f _ => ?_⟩
  · rcases hc with rfl | rfl <;> simp
  · have h0 : (fun (t : ℝ≥0) (_ : Ω) =>
        f c - f c - ∫ s in (0 : ℝ)..(t : ℝ), generator γ f c) = 0 := by
      funext t ω
      simp [hgen]
    simpa only [h0] using martingale_zero ℝ ℱ μ

/-- For every selection coefficient `γ`, the process frozen at `c ∈ {0, 1}` on a one-point
space is a Wright–Fisher diffusion with selection `γ` started at `c`. -/
noncomputable def frozenStart (γ : ℝ) {c : ℝ} (hc : c = 0 ∨ c = 1) : WrightFisherStart.{0} γ c where
  Ω := Unit
  μ := Measure.dirac ()
  ℱ := ⊥
  X := fun _ _ => c
  isSolution := isWrightFisherSolution_const hc γ ⊥ _
  ae_initial := ae_of_all _ fun _ => rfl

/-- The neutral realization `modifiedProcess x` under `rawMeasure x` is a Wright–Fisher
diffusion with selection `0` started at `x`, for every `x ∈ [0, 1]`. -/
noncomputable def neutralStart (x : I) : WrightFisherStart.{0} 0 x where
  Ω := SamplePath
  μ := rawMeasure x
  ℱ := naturalFiltration x
  X := modifiedProcess x
  isSolution := isWrightFisherSolution_zero_modifiedProcess x
  ae_initial := ae_of_all _ fun ω => modifiedProcess_zero x ω

/-- `1 / M ∈ [0, 1]` for every `M : ℕ` (`1 / 0 = 0`). -/
theorem one_div_natCast_mem_Icc (M : ℕ) : (1 / (M : ℝ)) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact div_le_one_of_le₀ (by exact_mod_cast hM) (by positivity)

/-- For every `γ`, started at `1` the allele is fixed with probability `q_γ(1) = 1`. -/
example (γ : ℝ) :
    (frozenStart γ (c := 1) (Or.inr rfl)).μ.real
        {ω | hittingAfter (frozenStart γ (c := 1) (Or.inr rfl)).X {1} 0 ω ≠ ⊤} = 1 := by
  rw [WrightFisherStart.measureReal_hittingAfter_ne_top, kimuraFixation_one_right]

/-- For every `γ`, started at `0` the allele is never fixed: `ℙ(τ₁ < ∞) = q_γ(0) = 0`. -/
example (γ : ℝ) :
    (frozenStart γ (c := 0) (Or.inl rfl)).μ.real
        {ω | hittingAfter (frozenStart γ (c := 0) (Or.inl rfl)).X {1} 0 ω ≠ ⊤} = 0 := by
  rw [WrightFisherStart.measureReal_hittingAfter_ne_top, kimuraFixation_zero_right]

/-- For every `γ` and `t`, started at `0`: `ℙ*_0(τ₁ ≤ t) = 0`, as the event `τ₁ ≠ ⊤` is null
(`q_γ(0) = 0`). -/
example (γ : ℝ) (t : ℝ≥0) :
    conditionedFixationCDF (frozenStart γ (c := 0) (Or.inl rfl)).μ
      (frozenStart γ (c := 0) (Or.inl rfl)).X t = 0 := by
  refine conditionedFixationCDF_of_measure_eq_zero ?_ t
  have h := (frozenStart γ (c := 0) (Or.inl rfl)).measureReal_hittingAfter_ne_top
  rw [kimuraFixation_zero_right] at h
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h

/-! ### The arrivals, the random field and Campbell's formula -/

/-- For every `M`, `ν`, `t` and every probability measure `μ` on the paths, the arrival
intensity has total mass `M ν t`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ)
    (ν t : ℝ≥0) : arrivalIntensity M ν t μ univ = ((M * ν * t : ℝ≥0) : ℝ≥0∞) := by
  rw [arrivalIntensity, ← univ_prod_univ, Measure.prod_prod]
  simp [Real.volume_Icc, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def, mul_assoc]

/-- For every `M`, `ν`, `t` and every probability measure `μ` on the paths, no arrival is after
`t`: the arrival intensity of `(t, ∞) × Ω` is `0`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ)
    (ν t : ℝ≥0) : arrivalIntensity M ν t μ (Ioi (t : ℝ) ×ˢ univ) = 0 :=
  measure_mono_null (Set.prod_mono (s₂ := (Icc (0 : ℝ) t)ᶜ)
    (fun s (hs : s ∈ Ioi (t : ℝ)) (h : s ∈ Icc (0 : ℝ) t) => not_le.2 (mem_Ioi.1 hs) h.2)
    subset_rfl) (arrivalIntensity_compl_Icc M ν t μ)

/-- The mutation that arrived at time `1` has at time `3` the frequency of its path at time
`3 - 1 = 2`; here the path is `u ↦ u` on a one-point space. -/
example : frequencyField (fun u (_ : Unit) => (u : ℝ)) 3 (Measure.dirac ((1 : ℝ), ())) =
    Measure.dirac 2 := by
  rw [frequencyField, Measure.map_dirac' (by fun_prop)]
  norm_num

/-- For every `γ`, `M`, `ν`, `t`, for the process frozen at `1` and `f = 1`,
`𝔼⟨𝒳^M_t, 1⟩ = M ν t`: the mean number of
arrivals by time `t`. -/
example (γ : ℝ) (M : ℕ) (ν t : ℝ≥0) :
    expectedField M ν t (frozenStart γ (c := 1) (Or.inr rfl)).μ
      (frozenStart γ (c := 1) (Or.inr rfl)).X (fun _ => 1) = M * ν * t := by
  rw [WrightFisherStart.expectedField_eq _ M ν t measurable_const (C := 1)
    (fun _ _ => by simp)]
  simp

/-- For every `γ`, `M`, `ν`, `t`, for the process frozen at `0` and `f y = y (1 - y)`, which
vanishes at `0`, `𝔼⟨𝒳^M_t, f⟩ = 0`: lost mutations do not count. -/
example (γ : ℝ) (M : ℕ) (ν t : ℝ≥0) :
    expectedField M ν t (frozenStart γ (c := 0) (Or.inl rfl)).μ
      (frozenStart γ (c := 0) (Or.inl rfl)).X (fun y => y * (1 - y)) = 0 := by
  rw [WrightFisherStart.expectedField_eq _ M ν t (by fun_prop) (C := 1) (fun y hy => by
    rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2])]
  simp only [show ∀ u ω, (frozenStart γ (c := 0) (Or.inl rfl)).X u ω = 0 from fun _ _ => rfl]
  simp

/-! ### The classes `𝓕` and `𝓕₀` -/

/-- The heterozygosity-type function `y (1 - y)` is in `𝓕₀`: it is in `𝓕` and vanishes at `1`. -/
theorem isSpectrumTest_mul_one_sub :
    IsSpectrumTest (fun y => y * (1 - y)) ∧ (fun y : ℝ => y * (1 - y)) 1 = 0 := by
  refine ⟨⟨by fun_prop, ⟨1, fun y hy => by rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2]⟩,
    by simp, ?_⟩, by simp⟩
  refine (by fun_prop : Continuous fun y : ℝ => 1 - y).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self |>.congr_fun (fun y hy => ?_) measurableSet_Ioc
  have : y ≠ 0 := hy.1.ne'
  field_simp

/-- The indicator of `{1}`, which counts the fixed mutations, is in `𝓕` but not in `𝓕₀`. -/
theorem isSpectrumTest_indicator_one :
    IsSpectrumTest (Set.indicator {1} fun _ => (1 : ℝ)) ∧
      Set.indicator {(1 : ℝ)} (fun _ => (1 : ℝ)) 1 ≠ 0 := by
  refine ⟨⟨(measurable_const.indicator (measurableSet_singleton _)),
    ⟨1, fun y _ => by by_cases h : y = 1 <;> simp [Set.indicator, h]⟩, by simp, ?_⟩, by simp⟩
  refine (integrableOn_zero).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (Measure.ae_ne volume (1 : ℝ)).filter_mono ae_restrict_le] with y _ hy1
  simp [Set.indicator, hy1]

/-- Non-vacuity of the hypotheses of the deferred limit theorem `tendsto_expectedField`, at
`γ = 0`: neutral diffusions from `1 / M` and from every `x ∈ [0, 1]`, and `f = y (1 - y) ∈ 𝓕₀`. -/
example : ∃ (_ : ∀ M : ℕ, WrightFisherStart.{0} 0 (1 / M)) (_ : ∀ x : I, WrightFisherStart.{0} 0 x)
    (f : ℝ → ℝ), IsSpectrumTest f ∧ f 1 = 0 :=
  ⟨fun M => neutralStart ⟨1 / M, one_div_natCast_mem_Icc M⟩, neutralStart,
    fun y => y * (1 - y), isSpectrumTest_mul_one_sub⟩

/-- For every `γ`, with `f` the indicator of `{1}`, `f - f(1) q_γ ∈ 𝓕₀`: it is in `𝓕` and
vanishes at `1`. -/
example (γ : ℝ) :
    IsSpectrumTest (fun y => Set.indicator {(1 : ℝ)} (fun _ => (1 : ℝ)) y -
      Set.indicator {(1 : ℝ)} (fun _ => (1 : ℝ)) 1 * kimuraFixation γ y) ∧
    Set.indicator {(1 : ℝ)} (fun _ => (1 : ℝ)) 1 -
      Set.indicator {(1 : ℝ)} (fun _ => (1 : ℝ)) 1 * kimuraFixation γ 1 = 0 :=
  ⟨isSpectrumTest_indicator_one.1.sub_kimuraFixation γ, sub_kimuraFixation_one _ γ⟩

end DomainsTest.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
