/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Transcriptomics.GenerationStructuredBranchingSDEGenerationStructuredMasterEquation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the generation-structured master equation

A birth-death process with division rate `2` and death rate `1` is realized explicitly on a product
space, with the one-point state space `State 0`. Constant functions are then compactly supported, so
the equations of `generation_structured_master_equation` determine the expected sizes of the
generations and of the population: `exp (-3 t)` for generation zero, `4 t exp (-3 t)` for generation
one and `exp t` for the whole population.
-/

namespace DomainsTest.Biology.Transcriptomics
namespace GenerationStructuredBranchingSDEGenerationStructuredMasterEquation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open WantedExt.Biology.GenerationStructuredBranchingSDEWanted

/-! ### An explicit realization -/

/-- Indices of the driving variables on the one-point state space. -/
abbrev Idx := Unit ⊕ (Cell × (Fin 0 ⊕ Bool))

/-- The sample space: one real number for each driving variable. -/
abbrev Sample := Idx → ℝ

/-- Clocks are unit exponential and marks uniform; the value of the initial state is not used. -/
noncomputable def coordLaw : Idx → Measure ℝ
  | .inr (_, .inr true) => volume.restrict (Icc (0 : ℝ) 1)
  | _ => expMeasure 1

instance instIsProbabilityMeasureCoordLaw (i : Idx) : IsProbabilityMeasure (coordLaw i) := by
  have h1 := isProbabilityMeasure_expMeasure one_pos
  have h2 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rcases i with _ | ⟨a, k | _ | _⟩ <;> simp only [coordLaw] <;> infer_instance

/-- The joint law of independent clocks and marks. -/
noncomputable def law : Measure Sample := Measure.infinitePi coordLaw

instance instIsProbabilityMeasureLaw : IsProbabilityMeasure law := by
  unfold law
  infer_instance

/-- The driving variables are the coordinates. -/
def drivers : Drivers 0 Sample where
  initial _ := 0
  brownian _ _ _ := 0
  clock a ω := ω (.inr (a, .inr false))
  mark a ω := ω (.inr (a, .inr true))

/-- A cell with mark `m` divides when `3 m < 2`. -/
noncomputable def cellDivides (a : Cell) (ω : Sample) : Bool :=
  @decide (ω (.inr (a, .inr true)) * (2 + 1) < 2) (Classical.propDecidable _)

/-- Cell lifetime `ENNReal.ofReal (c / 3)` (`c / 3` for `c ≥ 0`, truncated to `0` for `c < 0`). -/
noncomputable def cellLifetime (a : Cell) (ω : Sample) : ℝ≥0∞ :=
  ENNReal.ofReal (ω (.inr (a, .inr false)) / 3)

/-- Daughters are born when their mother divides. -/
noncomputable def cellBirth : Cell → Sample → ℝ≥0∞
  | [], _ => 0
  | _ :: a, ω => if cellDivides a ω = true then cellBirth a ω + cellLifetime a ω else ⊤

/-- The genealogy of the birth-death process. -/
noncomputable def genealogy : Genealogy 0 Sample where
  birth := cellBirth
  lifetime := cellLifetime
  path _ _ _ := 0
  divides := cellDivides

theorem measurable_cellDivides (a : Cell) : Measurable (cellDivides a) := by
  refine measurable_to_bool ?_
  have h : cellDivides a ⁻¹' {true} = {ω | ω (.inr (a, .inr true)) * (2 + 1) < 2} := by
    ext ω
    simp [cellDivides]
  rw [h]
  exact measurableSet_lt ((measurable_pi_apply _).mul_const _) measurable_const

theorem measurable_cellLifetime (a : Cell) : Measurable (cellLifetime a) :=
  ((measurable_pi_apply _).div_const _).ennreal_ofReal

theorem measurable_cellBirth (a : Cell) : Measurable (cellBirth a) := by
  induction a with
  | nil => exact measurable_const
  | cons e a ih =>
    exact Measurable.ite (measurable_cellDivides a (measurableSet_singleton true))
      (ih.add (measurable_cellLifetime a)) measurable_const

theorem hasLaw_coord (i : Idx) : HasLaw (fun ω : Sample => ω i) (coordLaw i) law :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi coordLaw i).map_eq⟩

theorem iIndepFun_drivers : iIndepFun (driverFamily drivers) law := by
  let X : Idx → ℝ → ((ℝ≥0 → ℝ) ⊕ (ℝ ⊕ State 0)) := fun i x =>
    match i with
    | .inl _ => .inr (.inr 0)
    | .inr _ => .inr (.inl x)
  have hX : ∀ i, Measurable (X i) := by
    rintro (_ | _)
    · exact measurable_const
    · exact measurable_inr.comp measurable_inl
  have h : driverFamily drivers = fun i (ω : Sample) => X i (ω i) := ?_
  · rw [h]
    exact iIndepFun_infinitePi hX
  ext1 i
  ext1 ω
  rcases i with _ | ⟨a, k | _ | _⟩
  · rfl
  · exact k.elim0
  · rfl
  · rfl

/-- The birth-death process is a realization of the branching SDE with `b = 2` and `d = 1`. -/
theorem isBranchingSDE_genealogy :
    IsBranchingSDE law (Measure.dirac 0) (fun _ _ => 0) (fun _ _ => 2) (fun _ _ => 1) 1
      drivers genealogy := by
  refine ⟨⟨aemeasurable_const, ?_⟩, fun _ k => k.elim0, fun a => hasLaw_coord _,
    fun a => hasLaw_coord _, iIndepFun_drivers, fun a => ⟨measurable_cellBirth a,
      measurable_cellLifetime a, measurable_cellDivides a, measurable_const⟩,
    ae_of_all _ fun ω => ⟨rfl, rfl, fun a c => ?_, fun _ _ _ => rfl, fun a _ =>
      ⟨continuous_const, fun u => ⟨?_, Subsingleton.elim _ _⟩, fun u => ?_, fun _ => ?_⟩⟩⟩
  · change Measure.map (fun _ => 0) law = _
    rw [Measure.map_const, measure_univ, one_smul]
  · by_cases h1 : cellBirth a ω = ⊤ <;> by_cases h2 : cellDivides a ω = true <;>
      simp [genealogy, cellBirth, cellLifetime, h1, h2]
  · refine (intervalIntegrable_const (c := (0 : State 0))).congr fun r _ => ?_
    exact Subsingleton.elim _ _
  · change (u : ℝ≥0∞) < ENNReal.ofReal _ ↔ _
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal,
      lt_div_iff₀ (by simp)]
    simp only [hazard, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num [drivers]
  · simp [genealogy, cellDivides, drivers]

/-! ### Expected sizes of the generations and of the population -/

/-- The solution of a linear integral equation with a resonant source. -/
theorem eq_of_integral_equation {M : ℝ → ℝ} {c q x : ℝ}
    (hM : ∀ t, 0 ≤ t → IntervalIntegrable M volume 0 t)
    (h : ∀ t, 0 ≤ t → M t = x + ∫ s in (0 : ℝ)..t, (c * M s + q * Real.exp (c * s)))
    {t : ℝ} (ht : 0 ≤ t) : M t = (x + q * t) * Real.exp (c * t) := by
  have hi : IntervalIntegrable (fun s => c * M s + q * Real.exp (c * s)) volume 0 t :=
    ((hM t ht).const_mul c).add (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hF : ContinuousOn (fun s => x + ∫ r in (0 : ℝ)..s, (c * M r + q * Real.exp (c * r)))
      (Icc 0 t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le ht] at h1
    exact continuousOn_const.add h1
  have hMc : ContinuousOn M (Icc 0 t) := hF.congr fun s hs => h s hs.1
  have hder : ∀ s ∈ Ioo 0 t, HasDerivAt M (c * M s + q * Real.exp (c * s)) s := by
    intro s hs
    have h1 : ContinuousOn (fun r => c * M r + q * Real.exp (c * r)) (Ioo 0 t) :=
      (continuousOn_const.mul (hMc.mono Ioo_subset_Icc_self)).add (by fun_prop)
    have h2 : IntervalIntegrable (fun r => c * M r + q * Real.exp (c * r)) volume 0 s :=
      ((hM s hs.1.le).const_mul c).add (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h3 := (intervalIntegral.integral_hasDerivAt_right h2
      (h1.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (h1.continuousAt (isOpen_Ioo.mem_nhds hs))).const_add x
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using h r hr.1.le
  have hG := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => q) ht
    (f := fun s => M s * Real.exp (-(c * s))) (hMc.mul (by fun_prop)) (fun s hs => by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(c * s))) (Real.exp (-(c * s)) * -(c * 1)) s :=
        (((hasDerivAt_id s).const_mul c).neg).exp
      refine ((hder s hs).mul h1).congr_deriv ?_
      have h2 : Real.exp (c * s) * Real.exp (-(c * s)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination q * h2) intervalIntegrable_const
  have h0 := h 0 le_rfl
  rw [intervalIntegral.integral_same, add_zero] at h0
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_zero, neg_zero,
    Real.exp_zero, mul_one, h0] at hG
  have h2 : Real.exp (-(c * t)) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (-M t) * h2 - Real.exp (c * t) * hG

/-- The theorem applied to the explicit realization. -/
theorem master_equation :
    type_of% (generation_structured_master_equation 0 Sample law (Measure.dirac 0)
      (fun _ _ => 0) (fun _ _ => 2) (fun _ _ => 1) 1 zero_le_one (fun _ => differentiable_const _)
      (measurable_of_subsingleton_codomain _) ⟨0, fun _ x y => by simp [Subsingleton.elim x y]⟩
      measurable_const measurable_const (fun _ _ => by norm_num) ⟨3, fun _ _ => by norm_num⟩
      drivers genealogy isBranchingSDE_genealogy) :=
  generation_structured_master_equation 0 Sample law (Measure.dirac 0)
  (fun _ _ => 0) (fun _ _ => 2) (fun _ _ => 1) 1 zero_le_one (fun _ => differentiable_const _)
  (measurable_of_subsingleton_codomain _) ⟨0, fun _ x y => by simp [Subsingleton.elim x y]⟩
  measurable_const measurable_const (fun _ _ => by norm_num) ⟨3, fun _ _ => by norm_num⟩
  drivers genealogy isBranchingSDE_genealogy

theorem hasCompactSupport_one : HasCompactSupport fun _ : State 0 => (1 : ℝ) :=
  HasCompactSupport.of_compactSpace _

theorem diffusionOperator_one (t : ℝ≥0) (x : State 0) :
    diffusionOperator (fun _ _ => 0) 1 t (fun _ => 1) x = 0 := by
  have h : Laplacian.laplacian (fun _ : State 0 => (1 : ℝ)) x = 0 := by
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [diffusionOperator, h, Subsingleton.elim (gradient _ x) 0]
  simp

/-- The expected size of generation `m`. -/
noncomputable def generationSize (m : ℤ) (t : ℝ) : ℝ :=
  (intensity law genealogy t.toNNReal m).real univ

theorem generationRHS_one (m : ℕ) (t : ℝ) :
    generationRHS law genealogy (fun _ _ => 0) (fun _ _ => 2) (fun _ _ => 1) 1 m (fun _ => 1)
      t.toNNReal = -3 * generationSize m t + 4 * generationSize (m - 1) t := by
  simp only [generationRHS, diffusionOperator_one, integral_const, smul_eq_mul, generationSize]
  ring

theorem generationSize_eq (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => -3 * generationSize m s + 4 * generationSize (m - 1) s)
      volume 0 t ∧
    generationSize m t = (if m = 0 then 1 else 0) +
      ∫ s in (0 : ℝ)..t, (-3 * generationSize m s + 4 * generationSize (m - 1) s) := by
  obtain ⟨-, -, -, h0, h, -⟩ := master_equation
  obtain ⟨h1, h2⟩ := h t.toNNReal m (fun _ => 1) contDiff_const hasCompactSupport_one
  simp only [generationRHS_one, Real.coe_toNNReal _ ht, h0, integral_const, smul_eq_mul,
    mul_one] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  congr 1
  split_ifs <;> simp

/-- The size of a generation whose source term is `q exp (-3 t)`. -/
theorem generationSize_of_source (m : ℕ) {q x : ℝ} (hx : x = if m = 0 then 1 else 0)
    (hq : ∀ r, 0 ≤ r → 4 * generationSize (m - 1) r = q * Real.exp (-3 * r)) {t : ℝ}
    (ht : 0 ≤ t) : generationSize m t = (x + q * t) * Real.exp (-3 * t) := by
  have hsrc : ∀ s, 0 ≤ s → ∀ r ∈ uIcc 0 s,
      -3 * generationSize m r + 4 * generationSize (m - 1) r =
        -3 * generationSize m r + q * Real.exp (-3 * r) := by
    intro s hs r hr
    rw [uIcc_of_le hs] at hr
    rw [hq r hr.1]
  refine eq_of_integral_equation (fun s hs => ?_) (fun s hs => ?_) ht
  · have h2 := (generationSize_eq m hs).1.congr fun r hr => hsrc s hs r (uIoc_subset_uIcc hr)
    have h3 : IntervalIntegrable (fun r => q * Real.exp (-3 * r)) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine ((h2.sub h3).const_mul (-3)⁻¹).congr fun r _ => ?_
    change (-3)⁻¹ * (-3 * generationSize m r + q * Real.exp (-3 * r) -
      q * Real.exp (-3 * r)) = generationSize m r
    ring
  · rw [hx, ← intervalIntegral.integral_congr (hsrc s hs)]
    exact (generationSize_eq m hs).2

/-- The founder is alive at time `t` with probability `exp (-3 t)`. -/
theorem generationSize_zero {t : ℝ} (ht : 0 ≤ t) : generationSize 0 t = Real.exp (-3 * t) := by
  have h := generationSize_of_source 0 (q := 0) (x := 1) (by simp) (fun r _ => ?_) ht
  · simpa using h
  · have h := master_equation.2.2.1 r.toNNReal
    simp [generationSize, h]

/-- The expected number of living daughters of the founder is `4 t exp (-3 t)`. -/
theorem generationSize_one {t : ℝ} (ht : 0 ≤ t) :
    generationSize 1 t = 4 * t * Real.exp (-3 * t) := by
  have h := generationSize_of_source 1 (q := 4) (x := 0) (by simp) (fun r hr => ?_) ht
  · simpa using h
  · rw [Nat.cast_one, sub_self, generationSize_zero hr]

/-- The expected number of living cells is `exp t`. -/
theorem integral_populationSize {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (populationMeasure genealogy t.toNNReal ω).real univ ∂law = Real.exp t := by
  obtain ⟨-, -, -, -, -, -, -, hpair, h0, h⟩ := master_equation
  let M : ℝ → ℝ := fun s => (totalIntensity law genealogy s.toNNReal).real univ
  have hrhs : ∀ s : ℝ, totalRHS law genealogy (fun _ _ => 0) (fun _ _ => 2) (fun _ _ => 1) 1
      (fun _ => 1) s.toNNReal = M s := fun s => by
    simp only [totalRHS, diffusionOperator_one, integral_const, smul_eq_mul, M]
    ring
  have h1 : ∀ s, 0 ≤ s → IntervalIntegrable M volume 0 s ∧
      M s = 1 + ∫ r in (0 : ℝ)..s, M r := by
    intro s hs
    obtain ⟨h2, h3⟩ := h s.toNNReal (fun _ => 1) contDiff_const hasCompactSupport_one
    simp only [hrhs, Real.coe_toNNReal _ hs] at h2 h3
    exact ⟨h2, by simpa using h3⟩
  have h2 := eq_of_integral_equation (c := 1) (q := 0) (x := 1) (fun s hs => (h1 s hs).1)
    (fun s hs => by simpa using (h1 s hs).2) ht
  have h3 := (hpair t.toNNReal (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩).2
  simp only [integral_const, smul_eq_mul, mul_one] at h3
  rw [← h3]
  simpa [M] using h2

/-- The expected number of living daughters of the founder, as an average over the realization. -/
theorem integral_firstGenerationSize {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (generationMeasure genealogy t.toNNReal ω 1).real univ ∂law =
      4 * t * Real.exp (-3 * t) := by
  have h := (master_equation.2.1 t.toNNReal 1 (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).2
  simp only [integral_const, smul_eq_mul, mul_one, Nat.cast_one] at h
  rw [← h]
  exact generationSize_one ht

-- The population starts from one founder of generation zero.
example : intensity law genealogy 0 ((0 : ℕ) : ℤ) = Measure.dirac 0 ∧
    intensity law genealogy 0 ((1 : ℕ) : ℤ) = 0 ∧
    totalIntensity law genealogy 0 = Measure.dirac 0 :=
  ⟨by simpa using master_equation.2.2.2.1 0, by simpa using master_equation.2.2.2.1 1,
    master_equation.2.2.2.2.2.2.2.2.1⟩

-- The intensities are finite, and those of the generations sum to the total intensity.
example (t : ℝ≥0) (m : ℕ) : IsFiniteMeasure (intensity law genealogy t m) ∧
    IsFiniteMeasure (totalIntensity law genealogy t) ∧
    totalIntensity law genealogy t = Measure.sum fun m : ℕ => intensity law genealogy t m :=
  ⟨master_equation.1 t m, master_equation.2.2.2.2.2.2.1 t, master_equation.2.2.2.2.2.1 t⟩

end GenerationStructuredBranchingSDEGenerationStructuredMasterEquation
end DomainsTest.Biology.Transcriptomics
