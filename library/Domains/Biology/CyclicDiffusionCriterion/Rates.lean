/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.GoodPaths
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Rates along a sequence of good paths

A positive lower bound on a particular initial density is only used for the upper inequality
on that species. Convergence of log increments, unlike convergence of the log densities
divided by time, requires no lower bound on the starting densities.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}
  {l : Lyapunov d} {G : Set Trajectory} {ω : ℕ → Trajectory} {t : ℕ → ℝ≥0}
  {ν : ProbabilityMeasure State}

/-- The logarithmic increment of species `i` over a time interval starting at zero. -/
@[expose] public def logChange (i : Fin 3) (ω : Trajectory) (t : ℝ≥0) : ℝ :=
  log (ω t i : ℝ) - log (ω 0 i : ℝ)

/-- Any weak limit along good paths at times tending to infinity integrates the growth
control, under the standing assumptions. -/
public theorem Good.integrable (h : Good l P S G) (hd : StandingAssumptions d)
    (hw : ∀ n, ω n ∈ G) (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν)) :
    Integrable (growthControl d) (ν : Measure State) := by
  obtain ⟨B, hB, hb⟩ := avg_bound hd h.start h.power_error
  have hm := (ht.eventually (eventually_ge_atTop 1)).mono
    (fun n hn => (hb _ (hw n) _).2.2 hn)
  have hc := (l.compact_family hd (show 0 ≤ 2 * B by linarith)).isClosed
  exact l.integrable_growth hd (hc.mem_of_tendsto hv hm)

/-- Continuous observables bounded by a multiple of growth control pass to weak
occupation limits along sequences of good paths under the standing assumptions. -/
public theorem Good.time_average (h : Good l P S G) (hd : StandingAssumptions d)
    (hw : ∀ n, ω n ∈ G) (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν))
    {f : State → ℝ} (hf : Continuous f) {C : ℝ} (hg : ∀ x, |f x| ≤ C * growthControl d x) :
    Tendsto (fun n => (∫ r in (0 : ℝ)..(t n : ℝ), f (ω n r.toNNReal)) / (t n : ℝ))
      atTop (𝓝 (∫ x, f x ∂(ν : Measure State))) := by
  obtain ⟨B, hB, hb⟩ := avg_bound hd h.start h.power_error
  have hm := (ht.eventually (eventually_ge_atTop 1)).mono
    (fun n hn => (hb _ (hw n) _).2.2 hn)
  refine (l.integrals hd (by linarith : 0 ≤ 2 * B) hf hg hm hv).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  exact occupation_integral _ hn hf.measurable

/-- The log increment of an active coordinate divided by time converges to its invasion
rate along any weakly converging sequence of occupations of good paths at times tending to
infinity, under the standing assumptions. -/
public theorem Good.log_limit (h : Good l P S G) (hd : StandingAssumptions d)
    (hw : ∀ n, ω n ∈ G) (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν))
    {i : Fin 3} (hi : i ∈ S) :
    Tendsto (fun n => logChange i (ω n) (t n) / (t n : ℝ)) atTop (𝓝 (invasionRate d ν i)) := by
  obtain ⟨C, _, _, hg, _⟩ := noise_bound d
  have e := (h.time_average hd hw ht hv (corrected_continuous hd i) (fun x => hg x i)).add
    ((h.coord_error i hi).limit hw ht)
  rw [add_zero] at e
  refine e.congr fun n => ?_
  have he (r : ℝ) : generator d (fun z => log (z i)) (ω n r.toNNReal) =
      correctedGrowth d i (ω n r.toNNReal) :=
    (coordinate_test d i ((h.face _ (hw n) r.toNNReal i).mpr hi)).1
  simp only [fluctuation, he, coordinates, logChange, ← add_div]
  ring

private theorem upper (h : Good l P S G) (hd : StandingAssumptions d)
    (hw : ∀ n, ω n ∈ G) (ht : Tendsto t atTop atTop)
    {F : State → ℝ} (hf : ∀ x ∈ Face.states S, 0 < F x ∧ F x ≤ total x)
    {b : ℝ} (hb : 0 < b) (h₀ : ∀ n, b ≤ F (ω n 0)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (log (F (ω n (t n))) - log (F (ω n 0))) / (t n : ℝ) ≤ u n := by
  obtain ⟨B, hB, h⟩ := avg_bound hd h.start h.power_error
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ l.c Finset.univ_nonempty
  have hc := l.hc j
  have ha := l.ha
  have hr := NNReal.tendsto_coe_atTop.mpr ht
  have hlog : Tendsto (fun n => log (t n : ℝ) / (t n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr
  let D := log (2 * B) - l.a * (log (l.c j) + log b)
  refine ⟨fun n => ((log (t n : ℝ) + D) / (t n : ℝ)) / l.a, ?_, ?_⟩
  · simpa only [add_div, zero_add, zero_div] using
      (hlog.add (hr.const_div_atTop D)).div_const l.a
  filter_upwards [hr.eventually (eventually_ge_atTop 1)] with n hn
  let x := ω n (t n)
  have ht' : 0 < (t n : ℝ) := one_pos.trans_le hn
  have hB' := one_pos.trans_le hB
  have hz : x ∈ Face.states S := by
    exact ‹Good l P S G›.face _ (hw n) _
  have hm : l.c j * F x ≤ mass 1 l.c (coordinates x) := by
    apply (mul_le_mul_of_nonneg_left (hf _ hz).2 hc.le).trans
    rw [total, Finset.mul_sum]
    exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _))
      (x i).coe_nonneg)).trans (le_add_of_nonneg_left zero_le_one)
  have h₁ := log_le_log (mul_pos hc (hf _ hz).1) hm
  rw [log_mul hc.ne' (hf _ hz).1.ne'] at h₁
  have hu : weight l.c l.a x ≤ 2 * B * (t n : ℝ) :=
    (h _ (hw n) _).1.trans (by nlinarith)
  have h₂ := log_le_log (one_pos.trans_le (weight_one l.hc l.ha x)) hu
  rw [weight, log_rpow (one_pos.trans_le (mass_one l.hc x)), log_mul (by positivity) ht'.ne'] at h₂
  rw [le_div_iff₀ ha, div_mul_eq_mul_div, div_le_div_iff_of_pos_right ht']
  unfold D
  change (log (F x) - log (F (ω n 0))) * l.a ≤ _
  linarith [mul_le_mul_of_nonneg_left h₁ ha.le,
    mul_le_mul_of_nonneg_left (log_le_log hb (h₀ n)) ha.le]

/-- Under the standing assumptions, an active coordinate bounded below by `b > 0` at all
the starts has nonpositive invasion rate at a weak limit of occupations at times tending
to infinity on good paths. -/
public theorem Good.rate_le (h : Good l P S G) (hd : StandingAssumptions d)
    (hw : ∀ n, ω n ∈ G) (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν))
    {i : Fin 3} (hi : i ∈ S) {b : ℝ} (hb : 0 < b) (h₀ : ∀ n, b ≤ (ω n 0 i : ℝ)) :
    invasionRate d ν i ≤ 0 := by
  obtain ⟨u, hu, he⟩ := upper h hd hw ht (F := fun x => (x i : ℝ)) (fun x hx =>
    ⟨NNReal.coe_pos.mpr ((hx i).mpr hi), Finset.single_le_sum (f := fun j => (x j : ℝ))
      (fun j _ => (x j).coe_nonneg) (Finset.mem_univ i)⟩) hb h₀
  exact le_of_tendsto_of_tendsto (h.log_limit hd hw ht hv hi) hu he

/-- Under the standing assumptions let the initial total population be uniformly bounded
away from zero. Every continuous minorant of the log-total drift on a nonempty face,
bounded in absolute value on the orthant by a multiple of the growth control, has nonpositive
mean at a weak occupation limit along good paths at times tending to infinity. -/
public theorem Good.total_le [Nonempty S] (h : Good l P S G) (hd : StandingAssumptions d)
    (hw : ∀ n, ω n ∈ G) (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν))
    {b : ℝ} (hb : 0 < b) (h₀ : ∀ n, b ≤ total (ω n 0))
    {f : State → ℝ} (hf : Continuous f) {C : ℝ} (hg : ∀ x, |f x| ≤ C * growthControl d x)
    (hle : ∀ x ∈ Face.states S, f x ≤ logDrift d 0 1 x) :
    (∫ x, f x ∂(ν : Measure State)) ≤ 0 := by
  obtain ⟨u, hu, he⟩ := upper h hd hw ht (F := total) (fun _ hx => ⟨total_pos hx, le_rfl⟩) hb h₀
  have h' := (h.time_average hd hw ht hv hf hg).add (h.total_error.limit hw ht)
  rw [add_zero] at h'
  refine le_of_tendsto_of_tendsto h' hu ?_
  filter_upwards [he] with n hn
  refine le_trans ?_ hn
  let X := fun r : ℝ => ω n r.toNNReal
  have cx : Continuous X := (ω n).continuous.comp continuous_real_toNNReal
  have hx (r : ℝ) := h.face _ (hw n) r.toNNReal
  have e (z) : mass 0 1 (coordinates z) = total z := by simp [mass, coordinates, total]
  have hm (r) : 0 < mass 0 1 (coordinates (X r)) := by rw [e]; exact total_pos (hx r)
  have hL : Continuous (fun r => logDrift d 0 1 (X r)) := by
    have hd₁ (i) := (hd.drift_lipschitz i).continuous
    have hd₂ (i) := (hd.noise_lipschitz i).continuous
    have hm' := ((mass_smooth 0 1).continuous.comp closed_coordinates.continuous).comp cx
    have hd' : Continuous (fun r => massDrift d 1 (X r)) := by unfold massDrift; fun_prop
    have hn' : Continuous (fun r => massNoise d 1 (X r)) := by unfold massNoise; fun_prop
    exact (hd'.div hm' fun r => (hm r).ne').sub ((continuous_const.mul hn').div (hm'.pow 2)
      (fun r => pow_ne_zero 2 (hm r).ne'))
  have hi := intervalIntegral.integral_mono_on (μ := volume) (t n).coe_nonneg
    ((hf.comp cx).intervalIntegrable _ _) (hL.intervalIntegrable _ _) (fun r _ => hle _ (hx r))
  have hj (r) := (log_test d (hm r)).1
  simp only [fluctuation, Function.comp_apply, e, ← add_div]
  apply div_le_div_of_nonneg_right _ (t n).coe_nonneg
  change (∫ r in (0 : ℝ)..(t n : ℝ), f (X r)) + (_ -
    ∫ r in (0 : ℝ)..(t n : ℝ), generator d (log ∘ mass 0 1) (X r)) ≤ _
  simp only [hj]
  simp only [Function.comp_apply] at hi
  linarith only [hi]

end WantedExt.Biology.StochasticRockPaperScissorsWanted
