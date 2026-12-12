/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RepeatedSignificanceTests
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

namespace MathlibExtTest.Probability.RepeatedSignificanceTests

-- The deterministic lemma applied to the normalising sequence itself, whose ratio is eventually 1.
example (z : ℝ) :
    ∃ᶠ n : ℕ in atTop,
      z < √(2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) / √(n : ℝ) := by
  apply Real.frequently_lt_div_sqrt_of_limsup_div_sqrt_two_mul_log_log_eq_one
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : (fun n : ℕ ↦ √(2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) /
      √(2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hloglog.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hL hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_self (Real.sqrt_pos.2 (by positivity)).ne'
  rw [limsup_congr h1, limsup_const]

-- Independent standard Gaussian observations: the repeated one-sided test that rejects as soon
-- as `S_n / √n > z` rejects with probability one, for every level `z`.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n)) (hIndep : iIndepFun X μ)
    (hLaw : ∀ n, μ.map (X n) = gaussianReal 0 1) (z : ℝ) :
    μ {ω | ∃ n, 1 ≤ n ∧ z < (∑ i ∈ Finset.range n, X i ω) / √(n : ℝ)} = 1 := by
  have hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hMeas i).aemeasurable, (hMeas 0).aemeasurable, by rw [hLaw i, hLaw 0]⟩
  have hMemLp : MemLp (X 0) 2 μ := by
    have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
    rw [← hLaw 0] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hMeas 0).aemeasurable).1 h
  have hMean : μ[X 0] = 0 := by
    have h : ∫ x, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    rw [← hLaw 0, integral_map (hMeas 0).aemeasurable aestronglyMeasurable_id] at h
    exact h
  have hVar : 0 < Var[X 0; μ] := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [← hLaw 0, variance_map aemeasurable_id (hMeas 0).aemeasurable] at h
    rw [show X 0 = id ∘ X 0 from rfl, h]
    norm_num
  exact measure_exists_lt_sum_div_sqrt_eq_one X hMeas hIndep hIdent hMemLp hMean hVar z

-- The non-strict test `S_n / √n ≥ z` rejects with probability one too.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n)) (hIndep : iIndepFun X μ)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hMemLp : MemLp (X 0) 2 μ)
    (hMean : μ[X 0] = 0) (hVar : 0 < Var[X 0; μ]) (z : ℝ) :
    μ {ω | ∃ n, 1 ≤ n ∧ z ≤ (∑ i ∈ Finset.range n, X i ω) / √(n : ℝ)} = 1 := by
  refine le_antisymm prob_le_one ?_
  rw [← measure_exists_lt_sum_div_sqrt_eq_one X hMeas hIndep hIdent hMemLp hMean hVar z]
  exact measure_mono fun ω ⟨n, hn, hlt⟩ ↦ ⟨n, hn, hlt.le⟩

-- A concrete probability space: the coordinates of the infinite product of standard Gaussians
-- satisfy every hypothesis, and the repeated one-sided test rejects with probability one.
example (z : ℝ) :
    Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
      {ω : ℕ → ℝ | ∃ n, 1 ≤ n ∧ z < (∑ i ∈ Finset.range n, ω i) / √(n : ℝ)} = 1 := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) with hμ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hMeas : ∀ n, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hIndep : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hLaw : ∀ n, μ.map (X n) = gaussianReal 0 1 := fun n ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) n
  have hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hMeas i).aemeasurable, (hMeas 0).aemeasurable, by rw [hLaw i, hLaw 0]⟩
  have hMemLp : MemLp (X 0) 2 μ := by
    have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
    rw [← hLaw 0] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hMeas 0).aemeasurable).1 h
  have hMean : μ[X 0] = 0 := by
    have h : ∫ x, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    rw [← hLaw 0, integral_map (hMeas 0).aemeasurable aestronglyMeasurable_id] at h
    exact h
  have hVar : 0 < Var[X 0; μ] := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [← hLaw 0, variance_map aemeasurable_id (hMeas 0).aemeasurable] at h
    rw [show X 0 = id ∘ X 0 from rfl, h]
    norm_num
  exact measure_exists_lt_sum_div_sqrt_eq_one X hMeas hIndep hIdent hMemLp hMean hVar z

-- On the same concrete space, almost surely every level is exceeded by `S_n / √n` at infinitely
-- many sample sizes.
example :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1),
      ∀ z : ℝ, ∃ᶠ n in atTop, z < (∑ i ∈ Finset.range n, ω i) / √(n : ℝ) := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) with hμ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hMeas : ∀ n, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hIndep : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hLaw : ∀ n, μ.map (X n) = gaussianReal 0 1 := fun n ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) n
  have hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hMeas i).aemeasurable, (hMeas 0).aemeasurable, by rw [hLaw i, hLaw 0]⟩
  have hMemLp : MemLp (X 0) 2 μ := by
    have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
    rw [← hLaw 0] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hMeas 0).aemeasurable).1 h
  have hMean : μ[X 0] = 0 := by
    have h : ∫ x, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    rw [← hLaw 0, integral_map (hMeas 0).aemeasurable aestronglyMeasurable_id] at h
    exact h
  have hVar : 0 < Var[X 0; μ] := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [← hLaw 0, variance_map aemeasurable_id (hMeas 0).aemeasurable] at h
    rw [show X 0 = id ∘ X 0 from rfl, h]
    norm_num
  exact ae_forall_frequently_lt_sum_div_sqrt X hMeas hIndep hIdent hMemLp hMean hVar

-- The standardized repeated z-test, `S_n / (σ √n) ≥ z` with `σ = √Var(X_0)`, rejects with
-- probability one too.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n)) (hIndep : iIndepFun X μ)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hMemLp : MemLp (X 0) 2 μ)
    (hMean : μ[X 0] = 0) (hVar : 0 < Var[X 0; μ]) (z : ℝ) :
    μ {ω | ∃ n, 1 ≤ n ∧
      z ≤ (∑ i ∈ Finset.range n, X i ω) / (√(Var[X 0; μ]) * √(n : ℝ))} = 1 := by
  have hσ : 0 < √(Var[X 0; μ]) := Real.sqrt_pos.2 hVar
  refine le_antisymm prob_le_one ?_
  rw [← measure_exists_lt_sum_div_sqrt_eq_one X hMeas hIndep hIdent hMemLp hMean hVar
    (√(Var[X 0; μ]) * z)]
  refine measure_mono fun ω ⟨n, hn, hlt⟩ ↦ ⟨n, hn, ?_⟩
  rw [div_mul_eq_div_div_swap, le_div_iff₀ hσ]
  linarith

-- Almost surely the statistic exceeds a fixed level `z` at infinitely many sample sizes.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n)) (hIndep : iIndepFun X μ)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hMemLp : MemLp (X 0) 2 μ)
    (hMean : μ[X 0] = 0) (hVar : 0 < Var[X 0; μ]) (z : ℝ) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, z < (∑ i ∈ Finset.range n, X i ω) / √(n : ℝ) := by
  filter_upwards [ae_forall_frequently_lt_sum_div_sqrt X hMeas hIndep hIdent hMemLp hMean hVar]
    with ω hω
  exact hω z

/--
info: 'Real.frequently_lt_div_sqrt_of_limsup_div_sqrt_two_mul_log_log_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Real.frequently_lt_div_sqrt_of_limsup_div_sqrt_two_mul_log_log_eq_one

/--
info: 'ProbabilityTheory.ae_forall_frequently_lt_sum_div_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.ae_forall_frequently_lt_sum_div_sqrt

/--
info: 'ProbabilityTheory.measure_exists_lt_sum_div_sqrt_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.measure_exists_lt_sum_div_sqrt_eq_one

end MathlibExtTest.Probability.RepeatedSignificanceTests
