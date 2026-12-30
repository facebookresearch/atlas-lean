/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousOptionalStopping
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Probability.BrownianHittingTime
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Stopped tests for the population diffusion

A compact test and its square have bounded drifts. Optional sampling at the later of a fixed
time and the exit time makes the expected cross term between the drift and the remaining
martingale increment zero. Integrating over the fixed time gives the bracket identity without
assuming a stochastic integral representation.
-/

noncomputable section

namespace MathlibExt.Probability.Diffusion.Stopped

open MeasureTheory Filter Set Topology
open scoped NNReal
open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Ω → ℝ≥0} {T : ℝ≥0}

/-- For a continuous adapted real process the first time it hits zero, capped at `T`,
is a stopping time.
The level event is measurable by `measurableSet_exists_le_eq_of_continuous`. -/
public theorem stop_zero {X : ℝ≥0 → Ω → ℝ} (ha : Adapted ℱ X)
    (hc : ∀ ω, Continuous (X · ω)) (T : ℝ≥0) :
    IsStoppingTime ℱ fun ω => ((hittingBtwn X {0} 0 T ω : ℝ≥0) : WithTop ℝ≥0) := by
  intro t
  by_cases h : T ≤ t
  · have e : {ω | ((hittingBtwn X {0} 0 T ω : ℝ≥0) : WithTop ℝ≥0) ≤ ↑t} = univ :=
      eq_univ_of_forall fun ω => WithTop.coe_le_coe.mpr ((hittingBtwn_le ω).trans h)
    rw [e]
    exact MeasurableSet.univ
  have e : {ω | ((hittingBtwn X {0} 0 T ω : ℝ≥0) : WithTop ℝ≥0) ≤ ↑t} =
      {ω | ∃ s ≤ t, X s ω = 0} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe]
    constructor
    · intro hs
      refine ⟨_, hs, ?_⟩
      let S := Icc (0 : ℝ≥0) T ∩ (fun u => X u ω) ⁻¹' {0}
      have hc' : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage (hc ω))
      simp only [hittingBtwn_def] at hs ⊢
      split at hs
      · rename_i h₀
        obtain ⟨u, hu, hv⟩ := h₀
        rw [ite_eq_left ⟨u, hu, hv⟩]
        exact (hc'.sInf_mem ⟨u, hu, hv⟩).2
      · exact (h hs).elim
    · rintro ⟨s, hs, he⟩
      exact (hittingBtwn_le_of_mem bot_le (hs.trans (le_of_not_ge h)) he).trans hs
  rw [e]
  exact @measurableSet_exists_le_eq_of_continuous Ω X (ℱ t) 0 t
    (fun u hu => (ha u).mono (ℱ.mono hu) le_rfl) hc

private theorem future {M : ℝ≥0 → Ω → ℝ} (hm : Martingale M ℱ μ)
    (hc : ∀ ω, Continuous (M · ω)) (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0))
    (ht : ∀ ω, τ ω ≤ T) (s : ℝ≥0) {k : Ω → ℝ} (hk : Measurable[ℱ s] k)
    {C : ℝ} (hb : ∀ ω, |k ω| ≤ C) :
    (∫ ω, k ω * (M (max (τ ω) s) ω - M s ω) ∂μ) = 0 := by
  let σ := fun ω => (↑(max (τ ω) s) : WithTop ℝ≥0)
  have hσ : IsStoppingTime ℱ σ := by simpa [σ] using hτ.max_const s
  have hB : ∀ ω, σ ω ≤ ↑(max T s) := fun ω =>
    WithTop.coe_le_coe.mpr (max_le_max (ht ω) le_rfl)
  have hi := stoppedValue_ae_eq_condExp_of_le_of_continuous hm hc hσ
    (isStoppingTime_const ℱ (max T s)) hB (fun _ => le_rfl)
  have he := stoppedValue_ae_eq_condExp_of_le_of_continuous hm hc
    (isStoppingTime_const ℱ s) hσ (fun _ => WithTop.coe_le_coe.mpr (le_max_right _ _)) hB
  rw [stoppedValue_const, IsStoppingTime.measurableSpace_const] at he
  have i : Integrable (stoppedValue M σ) μ := integrable_condExp.congr hi.symm
  have hkm := (hk.mono (ℱ.le s) le_rfl).aestronglyMeasurable (μ := μ)
  have hkb : ∀ᵐ ω ∂μ, ‖k ω‖ ≤ C := .of_forall hb
  have ik := i.bdd_mul hkm hkb
  have ie := (hm.integrable s).bdd_mul hkm hkb
  have pull := condExp_mul_of_stronglyMeasurable_left hk.stronglyMeasurable ik i
  change (∫ ω, k ω * (stoppedValue M σ ω - M s ω) ∂μ) = 0
  simp only [mul_sub]
  rw [integral_sub ik ie, sub_eq_zero]
  change (∫ ω, (k * stoppedValue M σ) ω ∂μ) = _
  rw [← integral_condExp (ℱ.le s), integral_congr_ae pull]
  exact integral_congr_ae (by filter_upwards [he] with ω hω; simp only [Pi.mul_apply, hω])

/-- On a probability space, a continuous real martingale starting at zero has integrable
value with mean zero at any stopping time bounded by `T`, by
`stoppedValue_ae_eq_condExp_of_le_of_continuous`. -/
public theorem mean_zero {M : ℝ≥0 → Ω → ℝ} (hm : Martingale M ℱ μ)
    (hc : ∀ ω, Continuous (M · ω)) (hz : ∀ ω, M 0 ω = 0)
    (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) (ht : ∀ ω, τ ω ≤ T) :
    Integrable (fun ω => M (τ ω) ω) μ ∧ (∫ ω, M (τ ω) ω ∂μ) = 0 := by
  have he := stoppedValue_ae_eq_condExp_of_le_of_continuous hm hc hτ
    (isStoppingTime_const ℱ T) (fun ω => WithTop.coe_le_coe.mpr (ht ω)) (fun _ => le_rfl)
  refine ⟨integrable_condExp.congr he.symm, ?_⟩
  simpa [hz] using future hm hc hτ ht 0 (k := fun _ => 1) measurable_const
    (C := 1) (by simp)

/-- A continuous test along the paths, the drifts of the test and its square, and the two
martingale identities. The test and its drift have a common deterministic absolute bound. -/
public structure Test (ℱ : Filtration ℝ≥0 m) (μ : Measure Ω) where
  X : ℝ≥0 → Ω → ℝ
  a : ℝ≥0 → Ω → ℝ
  b : ℝ≥0 → Ω → ℝ
  cx : ∀ ω, Continuous (X · ω)
  ca : ∀ ω, Continuous (a · ω)
  cb : ∀ ω, Continuous (b · ω)
  ad : Adapted ℱ a
  bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ω, |X t ω| ≤ C ∧ |a t ω| ≤ C
  mt : Martingale (fun t ω => X t ω - X 0 ω -
    ∫ u in (0 : ℝ)..(t : ℝ), a u.toNNReal ω) ℱ μ
  sq : Martingale (fun t ω => X t ω ^ 2 - X 0 ω ^ 2 -
    ∫ u in (0 : ℝ)..(t : ℝ), b u.toNNReal ω) ℱ μ

namespace Test

variable (p : Test ℱ μ)

/-- Increment of the test from time zero, compensated by the integral of its drift. -/
@[expose] public def increment (t : ℝ≥0) (ω : Ω) : ℝ :=
  p.X t ω - p.X 0 ω - ∫ u in (0 : ℝ)..(t : ℝ), p.a u.toNNReal ω

/-- The drift of the square of a test minus twice the test times its drift. -/
@[expose] public def bracket (t : ℝ≥0) (ω : Ω) : ℝ :=
  p.b t ω - 2 * p.X t ω * p.a t ω

omit [IsProbabilityMeasure μ] in
/-- The compensated increments are continuous along every path. -/
public theorem continuous_increment (ω : Ω) : Continuous (p.increment · ω) := by
  have h := (p.ca ω).comp continuous_real_toNNReal
  exact ((p.cx ω).sub continuous_const).sub
    ((intervalIntegral.differentiable_integral_of_continuous h).continuous.comp
      NNReal.continuous_coe)

omit [IsProbabilityMeasure μ] in
private theorem uniform (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ ω, |p.increment t ω| ≤ C := by
  obtain ⟨C, hC, b⟩ := p.bd
  refine ⟨C + C + C * T, by positivity, ?_⟩
  intro t ht ω
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (b t ω).1 (b 0 ω).1)) ?_)
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
    (fun u _ => (b u.toNNReal ω).2)).trans ?_
  rw [sub_zero, abs_of_nonneg t.coe_nonneg]
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hC

private theorem cross (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0))
    (ht : ∀ ω, τ ω ≤ T) :
    let D := fun ω => ∫ u in (0 : ℝ)..(τ ω : ℝ),
      p.a u.toNNReal ω * (p.increment (τ ω) ω - p.increment u.toNNReal ω)
    Integrable D μ ∧ (∫ ω, D ω ∂μ) = 0 := by
  intro D
  let F (ω : Ω) (r : ℝ) := p.a r.toNNReal ω *
    (p.increment (max (τ ω) r.toNNReal) ω - p.increment r.toNNReal ω)
  have cm := p.continuous_increment
  have hF (ω : Ω) : Continuous (F ω) := by
    exact ((p.ca ω).comp continuous_real_toNNReal).mul
      (((cm ω).comp (continuous_const.max continuous_real_toNNReal)).sub
        ((cm ω).comp continuous_real_toNNReal))
  have tm : Measurable τ := by
    refine measurable_of_Iic fun s => ?_
    have he := (ℱ.le s) _ (hτ s)
    simpa only [preimage, mem_Iic, WithTop.coe_le_coe] using he
  have hm : Measurable (Function.uncurry p.increment) :=
    measurable_uncurry_of_continuous_of_measurable cm fun t =>
      (p.mt.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl
  have ha : Measurable (Function.uncurry p.a) :=
    measurable_uncurry_of_continuous_of_measurable p.ca fun t =>
      (p.ad t).mono (ℱ.le t) le_rfl
  have mf : Measurable (Function.uncurry F) := by
    have ht' : Measurable (fun q : Ω × ℝ => (q.2.toNNReal, q.1)) :=
      (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
    exact (ha.comp ht').mul ((hm.comp (((tm.comp measurable_fst).max
      (measurable_real_toNNReal.comp measurable_snd)).prodMk measurable_fst)).sub (hm.comp ht'))
  let ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  obtain ⟨K, hK, hk⟩ := p.bd
  obtain ⟨C, hC, hM⟩ := p.uniform T
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine Integrable.of_bound mf.aestronglyMeasurable (K * (C + C)) ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le mf.norm measurable_const)).2
      (.of_forall fun ω => ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' : r.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1.le]
      exact hr.2
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hk _ _).2 ((abs_sub _ _).trans
      (add_le_add (hM _ (max_le (ht ω) hr') ω) (hM _ hr' ω))) (abs_nonneg _) hK
  have he : D = fun ω => ∫ r, F ω r ∂ν := by
    funext ω
    change _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), F ω r
    rw [← intervalIntegral.integral_of_le T.coe_nonneg,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hF ω).intervalIntegrable 0 (τ ω : ℝ)) ((hF ω).intervalIntegrable _ _)]
    have hz : (∫ r in (τ ω : ℝ)..(T : ℝ), F ω r) = 0 := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr (ht ω))]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hr' : τ ω ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((τ ω).coe_nonneg.trans hr.1.le)]
        exact hr.1.le
      simp [F, max_eq_right hr']
    rw [hz, add_zero]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (τ ω).coe_nonneg] at hr
    have hr' : r.toNNReal ≤ τ ω := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
      exact hr.2
    simp only [F, max_eq_left hr']
  rw [he]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  have hz (r : ℝ) : (∫ ω, F ω r ∂μ) = 0 :=
    future p.mt cm hτ ht r.toNNReal (p.ad _) (C := K) (fun ω => (hk _ ω).2)
  simp only [hz, integral_zero]

omit [IsProbabilityMeasure μ] in
private theorem identity (t : ℝ≥0) (ω : Ω) :
    (∫ u in (0 : ℝ)..(t : ℝ), p.bracket u.toNNReal ω) =
      p.increment t ω ^ 2 - (p.X t ω ^ 2 - p.X 0 ω ^ 2 -
        ∫ u in (0 : ℝ)..(t : ℝ), p.b u.toNNReal ω) + 2 * p.X 0 ω * p.increment t ω +
        2 * ∫ u in (0 : ℝ)..(t : ℝ),
          p.a u.toNNReal ω * (p.increment t ω - p.increment u.toNNReal ω) := by
  let a (r : ℝ) := p.a r.toNNReal ω
  let b (r : ℝ) := p.b r.toNNReal ω
  let J (r : ℝ) := ∫ v in (0 : ℝ)..r, a v
  let f (r : ℝ) := a r * (p.increment t ω - p.increment r.toNNReal ω)
  let d := 2 * (p.increment t ω + p.X 0 ω)
  have ha : Continuous a := (p.ca ω).comp continuous_real_toNNReal
  have hb : Continuous b := (p.cb ω).comp continuous_real_toNNReal
  have hf : Continuous f := ha.mul (continuous_const.sub
    ((p.continuous_increment ω).comp continuous_real_toNNReal))
  have hj : Continuous J := (intervalIntegral.differentiable_integral_of_continuous ha).continuous
  have hsq : (∫ r in (0 : ℝ)..(t : ℝ), 2 * J r * a r) = J t ^ 2 := by
    have hder (r : ℝ) (_ : r ∈ uIcc (0 : ℝ) (t : ℝ)) :
        HasDerivAt (fun u => J u ^ 2) (2 * J r * a r) r := by
      simpa using ((ha.integral_hasStrictDerivAt 0 r).hasDerivAt.fun_pow 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (((continuous_const.mul hj).mul ha).intervalIntegrable _ _)]
    simp [J]
  have he : (∫ r in (0 : ℝ)..(t : ℝ), p.bracket r.toNNReal ω) =
      ∫ r in (0 : ℝ)..(t : ℝ), b r + 2 * f r - d * a r - 2 * J r * a r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [bracket, f, d, increment, Real.coe_toNNReal _ hr.1, a, b, J]
    ring
  rw [he, intervalIntegral.integral_sub, hsq, intervalIntegral.integral_sub,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  change (∫ r in (0 : ℝ)..(t : ℝ), b r) + 2 * (∫ r in (0 : ℝ)..(t : ℝ), f r) - d * J t - J t ^ 2 =
    p.increment t ω ^ 2 - (p.X t ω ^ 2 - p.X 0 ω ^ 2 - (∫ r in (0 : ℝ)..(t : ℝ), b r)) +
      2 * p.X 0 ω * p.increment t ω + 2 * (∫ r in (0 : ℝ)..(t : ℝ), f r)
  unfold d
  rw [show p.increment t ω = p.X t ω - p.X 0 ω - J t by rfl]
  ring

/-- For a test on a probability space with deterministic initial value almost surely, the
mean square of the compensated increment at any stopping time bounded by `T` is the mean
integrated bracket. Both random variables are integrable. -/
public theorem second_moment (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0))
    (ht : ∀ ω, τ ω ≤ T) {x : ℝ} (hx : ∀ᵐ ω ∂μ, p.X 0 ω = x) :
    Integrable (fun ω => p.increment (τ ω) ω ^ 2) μ ∧
    Integrable (fun ω => ∫ u in (0 : ℝ)..(τ ω : ℝ), p.bracket u.toNNReal ω) μ ∧
    (∫ ω, p.increment (τ ω) ω ^ 2 ∂μ) =
      ∫ ω, (∫ u in (0 : ℝ)..(τ ω : ℝ), p.bracket u.toNNReal ω) ∂μ := by
  let M := fun ω => p.increment (τ ω) ω
  let N := fun ω => p.X (τ ω) ω ^ 2 - p.X 0 ω ^ 2 -
    ∫ u in (0 : ℝ)..(τ ω : ℝ), p.b u.toNNReal ω
  let D := fun ω => ∫ u in (0 : ℝ)..(τ ω : ℝ),
    p.a u.toNNReal ω * (M ω - p.increment u.toNNReal ω)
  have hM : Integrable M μ ∧ (∫ ω, M ω ∂μ) = 0 :=
    mean_zero (M := p.increment) p.mt p.continuous_increment (by simp [increment]) hτ ht
  have hN : Integrable N μ ∧ (∫ ω, N ω ∂μ) = 0 := by
    refine mean_zero p.sq (fun ω => ?_) (by simp) hτ ht
    have h := (p.cb ω).comp continuous_real_toNNReal
    exact (((p.cx ω).pow 2).sub continuous_const).sub
      ((intervalIntegral.differentiable_integral_of_continuous h).continuous.comp
        NNReal.continuous_coe)
  have hD : Integrable D μ ∧ (∫ ω, D ω ∂μ) = 0 := p.cross hτ ht
  obtain ⟨C, _, hC⟩ := p.uniform T
  have hi : Integrable (fun ω => M ω ^ 2) μ := by
    simp only [pow_two]
    exact hM.1.bdd_mul hM.1.aestronglyMeasurable (.of_forall fun ω => hC _ (ht ω) ω)
  have he : (fun ω => ∫ u in (0 : ℝ)..(τ ω : ℝ), p.bracket u.toNNReal ω) =ᵐ[μ]
      fun ω => M ω ^ 2 - N ω + 2 * x * M ω + 2 * D ω := by
    filter_upwards [hx] with ω hω
    rw [p.identity, hω]
    simp only [M, N, D, hω]
  have h₁ : Integrable (fun ω => M ω ^ 2 - N ω) μ := hi.sub hN.1
  have h₂ := hM.1.const_mul (2 * x)
  have h₃ := hD.1.const_mul 2
  have h₄ : Integrable (fun ω => M ω ^ 2 - N ω + 2 * x * M ω) μ := h₁.add h₂
  refine ⟨hi, (h₄.add h₃).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add h₄ h₃, integral_add h₁ h₂,
    integral_sub hi hN.1, integral_const_mul, integral_const_mul, hN.2, hM.2, hD.2]
  simp [M]

end Test
end MathlibExt.Probability.Diffusion.Stopped
