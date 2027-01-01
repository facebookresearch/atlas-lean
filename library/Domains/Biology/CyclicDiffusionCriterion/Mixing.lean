/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.BoxTime
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total variation convergence in the interior

If the supremum of the asymptotic gaps were positive, choose a log ball on which each gap
is at most half that supremum. From every pair of starts there is a common time giving the
product of these balls uniformly positive probability. The averaging inequality then lowers
the upper bound by a fixed amount, contradicting the definition of the supremum.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal ProbabilityTheory

variable {d : KolmogorovData} {P : Kernel State Trajectory} {π : ProbabilityMeasure State}

private theorem local_bound (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    {ε : ℝ} (he : 0 < ε) : ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ interiorStates, Face.chart Finset.univ x ∈ ball 0 r →
      ∀ y ∈ interiorStates, Face.chart Finset.univ y ∈ ball 0 r → finalGap P (x, y) ≤ ε := by
  have := hp.probability
  have : Nonempty (↥(Finset.univ : Finset (Fin 3))) := ⟨⟨0, Finset.mem_univ _⟩⟩
  obtain ⟨T, _, r, hr, h⟩ := Face.local_overlap (S := Finset.univ) hd hp 0 he
  refine ⟨r, hr, ?_⟩
  rw [← Face.full]
  intro x hx bx y hy by'
  have : Nonempty Payoff := ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩
  refine (finalGap_bounds _ T).2.trans (ciSup_le fun f => ?_)
  let g := f.val ∘ Face.point Finset.univ
  have e (z) (hz : z ∈ Face.states Finset.univ) : forecast P T f.val z =
      ∫ ω, g (Face.chart Finset.univ (ω T)) ∂P z := by
    rw [forecast, integral_transition _ _ _ f.val.continuous.measurable]
    apply integral_congr_ae
    filter_upwards [Face.paths hp hz] with ω hω
    exact congrArg f.val (Face.point_logs (hω T)).symm
  rw [e _ hx, e _ hy]
  exact (le_abs_self _).trans (h x hx bx y hy by' g
    (f.val.continuous.comp (Face.lip_point Finset.univ).continuous)
    (fun _ => (abs_of_nonneg (f.property _).1).trans_le (f.property _).2))

private theorem improvement (hp : IsKolmogorovDiffusion d P) {A : Set State}
    (ha : MeasurableSet A) {M ε p : ℝ} (he : ε ≤ M) (h₀ : 0 ≤ p)
    (h : ∀ x ∈ interiorStates, ∀ y ∈ interiorStates, finalGap P (x, y) ≤ M)
    (hb : ∀ x ∈ interiorStates, x ∈ A → ∀ y ∈ interiorStates, y ∈ A → finalGap P (x, y) ≤ ε)
    {x y : State} (hx : x ∈ interiorStates) (hy : y ∈ interiorStates) {t : ℝ≥0}
    (h₁ : p ≤ (transition P t x).real A) (h₂ : p ≤ (transition P t y).real A) :
    finalGap P (x, y) ≤ M - p * p * (M - ε) := by
  have := hp.probability
  let ρ := (transition P t x).prod (transition P t y)
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have hs (z : State) (hz : z ∈ interiorStates) : ∀ᵐ a ∂transition P t z, a ∈ interiorStates := by
    rw [← Face.full] at hz ⊢
    exact transition_face hp t hz
  have hj : ∀ᵐ z ∂ρ, z ∈ interiorStates ×ˢ interiorStates := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurable_interior.prod measurable_interior)).mpr
    exact (hs _ hx).mono fun _ h₁' => (hs _ hy).mono fun _ h₂' => ⟨h₁', h₂'⟩
  let u := (A ×ˢ A).indicator (fun _ => M - ε)
  have hu : Integrable u ρ := (integrable_const _).indicator (ha.prod ha)
  have hm : ∀ᵐ z ∂ρ, finalGap P z ≤ M - u z := by
    filter_upwards [hj] with z hz
    by_cases h' : z ∈ A ×ˢ A
    · rw [show u z = M - ε from indicator_of_mem h' _, sub_sub_cancel]
      exact hb _ hz.1 h'.1 _ hz.2 h'.2
    rw [show u z = 0 from indicator_of_notMem h' _, sub_zero]
    exact h _ hz.1 _ hz.2
  refine (finalGap_le_average hp t x y).trans ((integral_mono_ae (integrable_finalGap hp ρ)
    ((integrable_const M).sub hu) hm).trans ?_)
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hu, integral_const, probReal_univ, one_smul]
  unfold u ρ
  rw [integral_indicator_const _ (ha.prod ha), smul_eq_mul, measureReal_prod_prod]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ h₀ measureReal_nonneg) (sub_nonneg.mpr he)) _

/-- For a Kolmogorov diffusion under the standing assumptions whose occupations converge
weakly almost surely from every interior start to the same probability of full interior
mass, the limiting gap is zero for every pair of interior states. -/
public theorem finalGap_zero (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hπ : (π : Measure State) interiorStates = 1)
    (hw : ∀ x ∈ interiorStates, ∀ᵐ ω ∂P x, Tendsto (occupationMeasure ω) atTop (𝓝 π))
    {x y : State} (hx : x ∈ interiorStates) (hy : y ∈ interiorStates) :
    finalGap P (x, y) = 0 := by
  have := hp.probability
  let U := interiorStates ×ˢ interiorStates
  let M := sSup (finalGap P '' U)
  have hb : BddAbove (finalGap P '' U) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact (finalGap_bounds z 0).2.trans (gap_mem _ _).2
  have h (a) (ha : a ∈ interiorStates) (b) (hb' : b ∈ interiorStates) :
      finalGap P (a, b) ≤ M := le_csSup hb ⟨(a, b), ⟨ha, hb'⟩, rfl⟩
  refine le_antisymm ((h x hx y hy).trans ?_) (finalGap_bounds _ 0).1
  by_contra! hM
  obtain ⟨r, hr, ha⟩ := local_bound hd hp (half_pos hM)
  obtain ⟨p, hp', ht⟩ := common_visit hd hp hπ hw hr
  have him : M ≤ M - p * p * (M - M / 2) := by
    refine csSup_le ⟨_, (x, y), ⟨hx, hy⟩, rfl⟩ ?_
    rintro _ ⟨⟨a, b⟩, ⟨ha', hb'⟩, rfl⟩
    obtain ⟨s, h₁, h₂⟩ := ht a ha' b hb'
    exact improvement hp ((Face.measurable_chart Finset.univ) isOpen_ball.measurableSet)
      (half_le_self hM.le) hp'.le h ha ha' hb' h₁ h₂
  linarith [mul_pos (mul_pos hp' hp') (sub_pos.mpr (half_lt_self hM))]

private theorem variation_bound (hp : IsKolmogorovDiffusion d P) (hi : IsInvariant P π)
    (t : ℝ≥0) (x : State) : tvDist (transition P t x) (π : Measure State) ≤
      2 * ∫ y, gap P t (x, y) ∂(π : Measure State) := by
  have := hp.probability
  have hm : Measurable (fun y => gap P t (x, y)) :=
    (measurable_gap hp _).comp (measurable_const.prodMk measurable_id)
  have ig : Integrable (fun y => gap P t (x, y)) (π : Measure State) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gap_mem _ _).1]
    exact (gap_mem _ _).2
  obtain ⟨A, hA⟩ := exists_isHahnDecomposition (transition P t x) (π : Measure State)
  have h : (transition P t x).real Aᶜ - (π : Measure State).real Aᶜ ≤
      ∫ y, gap P t (x, y) ∂(π : Measure State) := by
    apply set_bound _ hA.measurableSet.compl
    intro f cf bf
    let g : Payoff := ⟨BoundedContinuousFunction.ofNormedAddCommGroup f cf 1 (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bf z).1]; exact (bf z).2), bf⟩
    have hg : Integrable (forecast P t g.val) (π : Measure State) :=
      Integrable.of_bound (hp.feller t g.val).aestronglyMeasurable ‖g.val‖
        (.of_forall (forecast_bound _ _))
    have he := forecast_integral (P := P) t π g.val
    have hs : transition P t ∘ₘ (π : Measure State) = (π : Measure State) := hi t
    rw [hs] at he
    have hl := integral_mono ((integrable_const (forecast P t g.val x)).sub hg) ig
      (fun y => forecast_sub_le t g (x, y))
    simp only [Pi.sub_apply] at hl
    rw [integral_sub (integrable_const _) hg, integral_const, probReal_univ, one_smul, ← he] at hl
    exact hl
  rw [hA.tvDist_eq]
  rw [measureReal_compl hA.measurableSet, measureReal_compl hA.measurableSet,
    probReal_univ, probReal_univ] at h ⊢
  linarith

/-- For a Kolmogorov diffusion under the standing assumptions with invariant probability
of full interior mass and almost sure weak occupation convergence to it from all interior
states, the transition laws from each such state converge to it in total variation. -/
public theorem mixing (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hi : IsInvariant P π) (hπ : (π : Measure State) interiorStates = 1)
    (hw : ∀ x ∈ interiorStates, ∀ᵐ ω ∂P x, Tendsto (occupationMeasure ω) atTop (𝓝 π))
    {x : State} (hx : x ∈ interiorStates) :
    Tendsto (fun t => etvDist (transition P t x) (π : Measure State)) atTop (𝓝 0) := by
  have := hp.probability
  have hl : Tendsto (fun t => ∫ y, gap P t (x, y) ∂(π : Measure State)) atTop (𝓝 0) := by
    have he : ∀ᵐ y ∂(π : Measure State), Tendsto (fun t => gap P t (x, y)) atTop (𝓝 0) := by
      filter_upwards [(mem_ae_iff_prob_eq_one measurable_interior).mpr hπ] with y hy
      simpa only [finalGap_zero hd hp hπ hw hx hy] using gap_limit hp (x, y)
    have hm (t) : Measurable (fun y => gap P t (x, y)) :=
      (measurable_gap hp _).comp (measurable_const.prodMk measurable_id)
    have hb (t y) : ‖gap P t (x, y)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (gap_mem _ _).1]
      exact (gap_mem _ _).2
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun t => (hm t).aestronglyMeasurable) (.of_forall fun t => .of_forall (hb t))
      (integrable_const _) he
  have h₂ := hl.const_mul 2
  rw [mul_zero] at h₂
  have htv := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun _ => tvDist_nonneg) (fun t => variation_bound hp hi t x)
  simpa only [ofReal_tvDist, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htv

end WantedExt.Biology.StochasticRockPaperScissorsWanted
