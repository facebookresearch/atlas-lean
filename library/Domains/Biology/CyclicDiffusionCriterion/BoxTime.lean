/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Distance
public import Domains.Biology.CyclicDiffusionCriterion.Components
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A simultaneous visit to a common box

Choose a continuous test supported in a box of the interior with stationary mean above
three quarters. For any pair of starting states, the sum of the expected occupation means
then exceeds three halves at large times. At some common time each marginal must give the
box probability at least one half.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {π : ProbabilityMeasure State}

private theorem cutoff (hπ : (π : Measure State) interiorStates = 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ f : Payoff, (3 : ℝ) / 4 < ∫ z, f.val z ∂(π : Measure State) ∧
      ∀ z, f.val z ≤ (Face.box Finset.univ R).indicator (1 : State → ℝ) z := by
  have h₀ : ENNReal.ofReal (3 / 4) < (π : Measure State) interiorStates := by
    rw [hπ, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  obtain ⟨K, hs, hk, hm⟩ := measurable_interior.exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) h₀
  have hi : IsOpen interiorStates := by
    simp only [interiorStates, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  rw [← Face.full] at hs hi
  have hc := Face.continuous_chart Finset.univ
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuousOn (hc.mono hs)
  let R := max 0 B + 1
  let U := Face.states Finset.univ ∩ Face.chart Finset.univ ⁻¹' ball 0 R
  have ho : IsOpen U := hc.isOpen_inter_preimage hi isOpen_ball
  have hku : K ⊆ U := by
    intro z hz
    refine ⟨hs hz, ?_⟩
    rw [mem_preimage, mem_ball, dist_zero_right]
    exact (hb z hz).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))
  obtain ⟨f, f₀, f₁, hf⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl hk.isClosed
    (disjoint_compl_left.mono_right hku)
  let g : Payoff := ⟨BoundedContinuousFunction.ofNormedAddCommGroup f f.continuous 1
    (fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hf z).1]; exact (hf z).2), hf⟩
  refine ⟨R, by unfold R; positivity, g, ?_, ?_⟩
  · have h : 3 / 4 < (π : Measure State).real K := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)] using
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hm
    rw [← integral_indicator_one hk.measurableSet] at h
    refine h.trans_le (integral_mono ((integrable_const _).indicator hk.measurableSet)
      (g.val.integrable _) ?_)
    intro z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      exact (f₁ hz).ge
    rw [indicator_of_notMem hz]
    exact (hf z).1
  intro z
  by_cases hz : z ∈ Face.box Finset.univ R
  · rw [indicator_of_mem hz]
    exact (hf z).2
  rw [indicator_of_notMem hz]
  apply (f₀ (x := z) ?_).le
  intro hu
  exact hz (Face.mem_box.mpr ⟨hu.1, (mem_ball_zero_iff.mp hu.2).le⟩)

private theorem expected (hp : IsKolmogorovDiffusion d P) (f : Payoff) (x : State)
    (h : ∀ᵐ ω ∂P x, Tendsto (occupationMeasure ω) atTop (𝓝 π)) :
    Tendsto (fun t : ℝ≥0 => (∫ r in (0 : ℝ)..(t : ℝ), forecast P r.toNNReal f.val x) / (t : ℝ))
      atTop (𝓝 (∫ z, f.val z ∂(π : Measure State))) := by
  have := hp.probability
  let F (r : ℝ) (ω : Trajectory) := f.val (ω r.toNNReal)
  have cf : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  let g (t : ℝ≥0) (ω : Trajectory) := (∫ r in (0 : ℝ)..(t : ℝ), F r ω) / (t : ℝ)
  have e (t : ℝ≥0) (ht : 0 < t) (ω : Trajectory) : g t ω =
      ∫ z, f.val z ∂(occupationMeasure ω t : Measure State) :=
    (occupation_integral _ ht f.val.continuous.measurable).symm
  have hlim : Tendsto (fun t => ∫ ω, g t ω ∂P x) atTop
      (𝓝 (∫ z, f.val z ∂(π : Measure State))) := by
    let L := ∫ z, f.val z ∂(π : Measure State)
    have he : (∫ _ : Trajectory, L ∂P x) = L := by simp
    change Tendsto _ _ (𝓝 L)
    rw [← he]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f.val‖)
      (.of_forall fun t => ?_) ?_ (integrable_const _) ?_
    · have ct : Continuous (g t) :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun ω r => F r ω) (cf.comp continuous_swap) _ _).div_const _
      exact ct.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with t ht
      refine .of_forall fun ω => ?_
      rw [e t ht]
      exact (norm_integral_le_of_norm_le_const (.of_forall fun z => f.val.norm_coe_le_norm z))
        |>.trans_eq (by simp)
    · filter_upwards [h] with ω hω
      refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω f.val).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht using (e t ht ω).symm
  refine hlim.congr fun t => ?_
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc (0 : ℝ) (t : ℝ))).prod (P x)) := by
    rw [uIoc_of_le t.coe_nonneg]
    refine Integrable.of_bound cf.aestronglyMeasurable ‖f.val‖ (.of_forall fun p => ?_)
    exact f.val.norm_coe_le_norm _
  have hf (r : ℝ) : forecast P r.toNNReal f.val x = ∫ ω, F r ω ∂P x :=
    integral_transition _ _ _ f.val.continuous.measurable
  simp only [g, hf, intervalIntegral_integral_swap hF, integral_div]

private theorem simultaneous (hp : IsKolmogorovDiffusion d P) (f : Payoff)
    (hf : (3 : ℝ) / 4 < ∫ z, f.val z ∂(π : Measure State)) (x y : State)
    (hx : ∀ᵐ ω ∂P x, Tendsto (occupationMeasure ω) atTop (𝓝 π))
    (hy : ∀ᵐ ω ∂P y, Tendsto (occupationMeasure ω) atTop (𝓝 π)) :
    ∃ t : ℝ≥0, 1 / 2 ≤ forecast P t f.val x ∧ 1 / 2 ≤ forecast P t f.val y := by
  have := hp.probability
  have hl := (expected hp f x hx).add (expected hp f y hy)
  obtain ⟨t, ht, h⟩ := ((eventually_gt_atTop 0).and
    (hl.eventually (lt_mem_nhds (show 3 / 2 < (∫ z, f.val z ∂(π : Measure State)) +
      ∫ z, f.val z ∂(π : Measure State) by linarith)))).exists
  let u (z : State) (s : ℝ) := forecast P s.toNNReal f.val z
  have hu (z : State) : Continuous (u z) := by
    have e (s : ℝ) : u z s = ∫ ω, f.val (ω s.toNNReal) ∂P z :=
      integral_transition _ _ _ f.val.continuous.measurable
    simp_rw [show u z = _ from funext e]
    exact continuous_of_dominated (bound := fun _ => ‖f.val‖)
      (fun _ => (f.val.continuous.comp (continuous_eval_const _)).aestronglyMeasurable)
      (fun _ => .of_forall fun _ => f.val.norm_coe_le_norm _)
      (integrable_const _) (.of_forall fun ω => by fun_prop)
  by_contra hn
  have hb (r : ℝ) : u x r + u y r ≤ 3 / 2 := by
    by_cases hxr : 1 / 2 ≤ u x r
    · have hyr : u y r < 1 / 2 := lt_of_not_ge fun h' => hn ⟨r.toNNReal, hxr, h'⟩
      linarith [show u x r ≤ 1 from (unit_forecast _ f _).2]
    linarith [show u y r ≤ 1 from (unit_forecast _ f _).2]
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) (t.coe_nonneg)
    (((hu x).add (hu y)).intervalIntegrable _ _) (intervalIntegrable_const (c := (3 : ℝ) / 2))
    (fun r _ => hb r)
  simp only [Pi.add_apply] at h₁
  rw [intervalIntegral.integral_add ((hu x).intervalIntegrable _ _)
      ((hu y).intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_comm (t : ℝ)] at h₁
  rw [← add_div, lt_div_iff₀ (NNReal.coe_pos.mpr ht)] at h
  exact h.not_ge h₁

/-- Suppose an interior probability is the almost sure weak occupation limit from each
interior start of a Kolmogorov diffusion under the standing assumptions. For each positive
radius there is a uniform `p > 0` such that from every pair of interior starts the two
transition laws at some common time each put mass at least `p` on the preimage of the log
ball of this radius centered at zero. The common time may depend on the pair. -/
public theorem common_visit (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hπ : (π : Measure State) interiorStates = 1)
    (hw : ∀ x ∈ interiorStates, ∀ᵐ ω ∂P x, Tendsto (occupationMeasure ω) atTop (𝓝 π))
    {r : ℝ} (hr : 0 < r) :
    let A := Face.chart Finset.univ ⁻¹' ball 0 r
    ∃ p : ℝ, 0 < p ∧ ∀ x ∈ interiorStates, ∀ y ∈ interiorStates, ∃ t : ℝ≥0,
      p ≤ (transition P t x).real A ∧ p ≤ (transition P t y).real A := by
  have := hp.probability
  have : Nonempty (↥(Finset.univ : Finset (Fin 3))) := ⟨⟨0, Finset.mem_univ _⟩⟩
  intro A
  obtain ⟨R, hR, f, hf, hb⟩ := cutoff hπ
  obtain ⟨u, _, p, h₀, hu⟩ := Face.reach (S := Finset.univ) hd hp hR 0 hr
  refine ⟨1 / 2 * p, by positivity, ?_⟩
  intro x hx y hy
  obtain ⟨s, h₁, h₂⟩ := simultaneous hp f hf x y (hw x hx) (hw y hy)
  have ha : MeasurableSet A := (Face.measurable_chart Finset.univ) isOpen_ball.measurableSet
  have hm := (Face.compact_box Finset.univ R).measurableSet
  have h (z : State) (hz : 1 / 2 ≤ forecast P s f.val z) :
      1 / 2 * p ≤ (transition P (s + u) z).real A := by
    have h₁' : 1 / 2 ≤ (transition P s z).real (Face.box Finset.univ R) := by
      rw [← integral_indicator_one hm]
      exact hz.trans (integral_mono (f.val.integrable _) ((integrable_const _).indicator hm) hb)
    exact (mul_le_mul_of_nonneg_right h₁' h₀.le).trans
      (transition_lower hp s u z ha hm (.of_forall hu))
  exact ⟨s + u, h x h₁, h y h₂⟩

end WantedExt.Biology.StochasticRockPaperScissorsWanted
