/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Restrictions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero growth of a resident species

Stationary endpoint log densities divided by time converge to zero in probability, even
without integrable logarithms. Along a subsequence the time averages of corrected growth
therefore tend to zero almost surely. Clipping the averages and bounding their tails by
time averages of the corresponding state-space tails gives the result in expectation.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ProbabilityTheory

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}
  {ν : ProbabilityMeasure State} {f : State → ℝ}

private def avg (f : State → ℝ) (t : ℝ≥0) (ω : Trajectory) : ℝ :=
  (∫ r in (0 : ℝ)..(t : ℝ), f (ω r.toNNReal)) / (t : ℝ)

private theorem avg_mean [IsMarkovKernel P] (hv : IsInvariant P ν) (hf : Continuous f)
    (hi : Integrable f (ν : Measure State)) {t : ℝ≥0} (ht : 0 < t) :
    let Q := P ∘ₘ (ν : Measure State)
    Integrable (avg f t) Q ∧ (∫ ω, avg f t ω ∂Q) = ∫ z, f z ∂(ν : Measure State) := by
  intro Q
  let m := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  have : IsFiniteMeasure m := by unfold m; infer_instance
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let X (r : ℝ) (ω : Trajectory) := ω r.toNNReal
  have cx (r) : Measurable (X r) := (continuous_eval_const _).measurable
  have em (r) : Q.map (X r) = (ν : Measure State) := hv.marginal _
  have e {g : State → ℝ} (hg : Continuous g) (r : ℝ) :
      (∫ ω, g (X r ω) ∂Q) = ∫ z, g z ∂(ν : Measure State) := by
    rw [← integral_map (cx r).aemeasurable hg.aestronglyMeasurable, em]
  let F (r : ℝ) (ω : Trajectory) := f (X r ω)
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry X; fun_prop
  have hF : Integrable (Function.uncurry F) (m.prod Q) := by
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    constructor
    · refine .of_forall fun r => ?_
      apply (integrable_map_measure hf.aestronglyMeasurable (cx r).aemeasurable).mp
      rwa [em]
    · have eq (r) : (∫ ω, ‖Function.uncurry F (r, ω)‖ ∂Q) =
          ∫ z, ‖f z‖ ∂(ν : Measure State) := e hf.norm r
      simp_rw [eq]
      exact integrable_const _
  have hAvg : avg f t = fun ω => (∫ r, F r ω ∂m) / (t : ℝ) := by
    funext ω
    rw [avg, intervalIntegral.integral_of_le t.coe_nonneg]
  rw [hAvg]
  refine ⟨hF.integral_prod_right.div_const _, ?_⟩
  rw [integral_div, ← integral_integral_swap hF]
  simp only [F, e hf, integral_const, smul_eq_mul, m, measureReal_def,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal t.coe_nonneg]
  exact mul_div_cancel_left₀ _ (NNReal.coe_pos.mpr ht).ne'

private theorem mean_zero [IsMarkovKernel P] (hv : IsInvariant P ν) (hf : Continuous f)
    (hi : Integrable f (ν : Measure State)) {t : ℕ → ℝ≥0} (ht : ∀ n, 0 < t n)
    (h : ∀ᵐ ω ∂(P ∘ₘ (ν : Measure State)), Tendsto (fun n => avg f (t n) ω) atTop (𝓝 0)) :
    (∫ z, f z ∂(ν : Measure State)) = 0 := by
  let Q := P ∘ₘ (ν : Measure State)
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let g (k : ℕ) (x : State) := max 0 (|f x| - (k : ℝ))
  have cg (k) : Continuous (g k) := by unfold g; fun_prop
  have bg (k x) : ‖g k x‖ ≤ |f x| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (sub_le_self _ (by positivity))
  have ig (k) := hi.abs.mono' (cg k).aestronglyMeasurable (.of_forall (bg k))
  have lim : Tendsto (fun k => ∫ x, g k x ∂(ν : Measure State)) atTop (𝓝 0) := by
    have h₀ (x : State) : Tendsto (fun k => g k x) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f x|)]
        with k hk using (max_eq_left (sub_nonpos.mpr hk)).symm
    simpa using tendsto_integral_of_dominated_convergence (μ := (ν : Measure State))
      (fun x => |f x|) (fun k => (cg k).aestronglyMeasurable)
      hi.abs (fun k => .of_forall (bg k)) (.of_forall h₀)
  apply abs_eq_zero.mp
  refine le_antisymm (ge_of_tendsto' lim fun k => ?_) (abs_nonneg _)
  let u (n : ℕ) (ω : Trajectory) := min (k : ℝ) |avg f (t n) ω|
  have i n := avg_mean hv hf hi (ht n)
  have mu (n) : AEStronglyMeasurable (u n) Q :=
    aestronglyMeasurable_const.inf (i n).1.abs.aestronglyMeasurable
  have bu (n) (ω) : ‖u n ω‖ ≤ k := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (abs_nonneg _))]
    exact min_le_left _ _
  have lu : Tendsto (fun n => ∫ ω, u n ω ∂Q) atTop (𝓝 0) := by
    have he : ∀ᵐ ω ∂Q, Tendsto (fun n => u n ω) atTop (𝓝 0) := by
      filter_upwards [h] with ω hω
      simpa only [abs_zero, min_eq_right (by positivity : (0 : ℝ) ≤ k)] using
        (tendsto_const_nhds (x := (k : ℝ))).min hω.abs
    simpa using tendsto_integral_of_dominated_convergence (fun _ => (k : ℝ)) mu
      (integrable_const _) (fun n => .of_forall (bu n)) he
  have ht' := lu.add_const (∫ x, g k x ∂(ν : Measure State))
  rw [zero_add] at ht'
  refine ge_of_tendsto' ht' fun n => ?_
  obtain ⟨ia, ea⟩ := i n
  obtain ⟨ib, eb⟩ := avg_mean hv (cg k) (ig k) (ht n)
  have iu : Integrable (u n) Q := Integrable.of_bound (mu n) k (.of_forall (bu n))
  rw [← ea, ← eb, ← integral_add iu ib]
  refine (abs_integral_le_integral_abs).trans (integral_mono ia.abs (iu.add ib) ?_)
  intro ω
  have hp := NNReal.coe_pos.mpr (ht n)
  change |avg f (t n) ω| ≤ min (k : ℝ) |avg f (t n) ω| + avg (g k) (t n) ω
  rw [← min_add_add_right, le_min_iff]
  have hg : 0 ≤ avg (g k) (t n) ω := div_nonneg
    (intervalIntegral.integral_nonneg_of_forall hp.le (fun r => le_max_left _ _)) hp.le
  refine ⟨?_, le_add_of_nonneg_right hg⟩
  let X := fun r : ℝ => ω r.toNNReal
  have cx : Continuous X := ω.continuous.comp continuous_real_toNNReal
  have hh := intervalIntegral.integral_mono_on (μ := volume) hp.le
    ((hf.comp cx).abs.intervalIntegrable _ _) ((continuous_const (y := (k : ℝ))).add
      ((cg k).comp cx) |>.intervalIntegrable _ _) (fun r _ => by
        change |f (X r)| ≤ (k : ℝ) + max 0 (|f (X r)| - k)
        linarith [le_max_right (0 : ℝ) (|f (X r)| - k)])
  simp only [Pi.add_apply] at hh
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (((cg k).comp cx).intervalIntegrable _ _), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hh
  unfold avg
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', mul_comm]
  exact (intervalIntegral.abs_integral_le_integral_abs hp.le).trans hh

/-- Under the mixture of paths started with an invariant law, the increment of any real
measurable observable divided by time tends to zero almost surely along some common sequence
of positive times tending to infinity. No integrability of the observable is required. -/
public theorem IsInvariant.endpoint (hv : IsInvariant P ν) {g : State → ℝ} (hg : Measurable g) :
    ∃ t : ℕ → ℝ≥0, (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      ∀ᵐ ω ∂(P ∘ₘ (ν : Measure State)),
        Tendsto (fun n => (g (ω (t n)) - g (ω 0)) / (t n : ℝ)) atTop (𝓝 0) := by
  let u := fun n : ℕ => (n : ℝ≥0) + 1
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono (fun n => le_add_of_nonneg_right
    zero_le_one) tendsto_natCast_atTop_atTop
  let F (n : ℕ) (x : State) := g x / (u n : ℝ)
  have hm (n) : Measurable (F n) := hg.div_const _
  have he : TendstoInMeasure (ν : Measure State) F atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
      (.of_forall fun x => (NNReal.tendsto_coe_atTop.mpr hu).const_div_atTop _)
  have h : TendstoInMeasure (P ∘ₘ (ν : Measure State))
      (fun n ω => F n (ω (u n))) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at he ⊢
    intro ε hε
    refine (he ε hε).congr fun n => ?_
    have e : MeasurableSet {x | ε ≤ ‖F n x - 0‖} :=
      measurableSet_le measurable_const ((hm n).sub measurable_const).norm
    exact (congrArg (fun m : Measure State => m {x | ε ≤ ‖F n x - 0‖})
      (hv.marginal (u n)).symm).trans (Measure.map_apply (continuous_eval_const _).measurable e)
  obtain ⟨k, hk, h'⟩ := h.exists_seq_tendsto_ae
  have ht := hu.comp hk.tendsto_atTop
  refine ⟨u ∘ k, fun n => by unfold u Function.comp; positivity, ht, ?_⟩
  filter_upwards [h'] with ω hω
  simpa only [sub_div, sub_zero, F, Function.comp_apply] using
    hω.sub ((NNReal.tendsto_coe_atTop.mpr ht).const_div_atTop (g (ω 0)))

private theorem residual (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hs : ∀ᵐ z ∂(ν : Measure State), z ∈ Face.states S) {i : Fin 3} (hi : i ∈ S)
    {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) :
    ∀ᵐ ω ∂(P ∘ₘ (ν : Measure State)), Tendsto (fun n => logChange i ω (t n) / (t n : ℝ) -
      avg (correctedGrowth d i) (t n) ω) atTop (𝓝 0) := by
  have : Nonempty S := ⟨⟨i, hi⟩⟩
  obtain ⟨l⟩ := lyapunov hd
  have hc := corrected_continuous hd i
  refine Measure.ae_comp_of_ae_ae (measurableSet_tendsto (𝓝 0) ?_) ?_
  · intro n
    have hav : Continuous (avg (correctedGrowth d i) (t n)) := by
      unfold avg
      refine Continuous.div_const ?_ _
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry
      fun_prop
    have ml (s : ℝ≥0) : Measurable (fun ω : Trajectory => log (ω s i : ℝ)) :=
      (show Continuous (fun ω : Trajectory => (ω s i : ℝ)) by fun_prop).measurable.log
    exact (((ml _).sub (ml _)).div_const _).sub hav.measurable
  filter_upwards [hs] with x hx
  have good := typical_good hd hp l (singleton_subset_iff.mpr hx)
    (zero_le_one.trans (weight_one l.hc l.ha x)) (by simp)
  filter_upwards [good.ae (mem_singleton x)] with ω hω
  obtain ⟨G, hg, hw⟩ := hω
  refine ((hg.coord_error i hi).limit (ω := fun _ => ω) (fun _ => hw) ht).congr fun n => ?_
  have he (r : ℝ) : generator d (fun z => log (z i)) (ω r.toNNReal) =
      correctedGrowth d i (ω r.toNNReal) :=
    (coordinate_test d i ((hg.face _ hw r.toNNReal i).mpr hi)).1
  simp only [fluctuation, he, coordinates, logChange, avg, sub_div]

/-- For a Kolmogorov diffusion under the standing assumptions, an invariant probability
concentrated on an exact face and integrating the growth control has zero invasion rate
for each species present on that face. -/
public theorem IsInvariant.resident (hv : IsInvariant P ν) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (hs : ∀ᵐ z ∂(ν : Measure State), z ∈ Face.states S)
    (hg : Integrable (growthControl d) (ν : Measure State)) {i : Fin 3} (hi : i ∈ S) :
    invasionRate d ν i = 0 := by
  have := hp.probability
  obtain ⟨C, _, _, hc, _⟩ := noise_bound d
  have hf := corrected_continuous hd i
  have hj := (hg.const_mul C).mono' hf.aestronglyMeasurable (.of_forall fun z => hc z i)
  obtain ⟨t, ht, ht', he⟩ := hv.endpoint (g := fun x => log (x i : ℝ)) (by fun_prop)
  apply mean_zero hv hf hj ht
  filter_upwards [he, residual hd hp hs hi ht'] with ω h₁ h₂
  simpa only [logChange, sub_zero, sub_sub_cancel] using h₁.sub h₂

end WantedExt.Biology.StochasticRockPaperScissorsWanted
