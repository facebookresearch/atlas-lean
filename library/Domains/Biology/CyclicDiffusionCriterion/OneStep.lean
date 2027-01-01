/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.FaceTest
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# One transition on a log face

Use the terminal time from above. On paths that did not exit the larger box the final payoff
is recovered pointwise. On the remaining paths only the mass bound on the Gaussian average
is needed. Thus no estimate depends on a modulus of continuity of the payoff.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted.Face

open MathlibExt.Probability.Diffusion
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Real Frozen
open scoped NNReal Matrix.Norms.Operator

private theorem remove_stop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (he : MeasurableSet E)
    {f : Ω → ℝ} (hf : Measurable f) (hf' : ∀ ω, |f ω| ≤ 1) {Y : ℝ → Ω → ℝ}
    {T B C : ℝ} (ht : T ≤ 1) (hb : 0 ≤ B) (g : ℝ → ℝ) (hg : ContinuousAt g T)
    (hi : ∀ u > T, Integrable (Y u) μ ∧ |(∫ ω, Y u ω ∂μ) - g u| ≤ C * √u)
    (hy : ∀ u ∈ Ioo T 2, ∀ ω, |Y u ω| ≤ B) (hl : ∀ ω ∉ E, Tendsto (Y · ω) (𝓝[>] T) (𝓝 (f ω))) :
    |(∫ ω, f ω ∂μ) - g T| ≤ (1 + B) * μ.real E + C * √T := by
  classical
  let Z := fun u => E.piecewise f (Y u)
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (.of_forall hf')
  have hz (u : ℝ) (hu : T < u) : Integrable (Z u) μ :=
    Integrable.piecewise he.nullMeasurableSet hfi.integrableOn (hi u hu).1.integrableOn
  have hmem : ∀ᶠ u in 𝓝[>] T, u ∈ Ioo T 2 :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith)))
  have hlim : Tendsto (fun u => ∫ ω, Z u ω ∂μ) (𝓝[>] T) (𝓝 (∫ ω, f ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1 + B)
      (hmem.mono fun u hu => (hz u hu.1).aestronglyMeasurable) ?_
      (integrable_const _) (.of_forall fun ω => ?_)
    · refine hmem.mono fun u hu => .of_forall fun ω => ?_
      rw [Real.norm_eq_abs]
      by_cases h : ω ∈ E
      · simpa [Z, h] using (hf' ω).trans (le_add_of_nonneg_right hb)
      · simpa [Z, h] using (hy u hu ω).trans (le_add_of_nonneg_left one_pos.le)
    · by_cases h : ω ∈ E
      · simp [Z, h]
      · simpa [Z, h] using hl ω h
  have hid : Tendsto (fun u : ℝ => u) (𝓝[>] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (hlim.sub (hg.tendsto.comp hid)).abs
    ((hid.sqrt.const_mul C).const_add ((1 + B) * μ.real E)) ?_
  filter_upwards [hmem] with u hu
  have e : |(∫ ω, Z u ω ∂μ) - ∫ ω, Y u ω ∂μ| ≤ (1 + B) * μ.real E := by
    rw [← integral_sub (hz u hu.1) (hi u hu.1).1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_const (1 + B)).indicator he)
      (.of_forall fun ω => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      by_cases h : ω ∈ E
      · simpa [Z, h] using (abs_sub _ _).trans (add_le_add (hf' ω) (hy u hu ω))
      · simp [Z, h]
    · rw [integral_indicator_const _ he, smul_eq_mul, mul_comm]
  exact (abs_sub_le _ (∫ ω, Y u ω ∂μ) _).trans (add_le_add e (hi u hu.1).2)

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}
  [Nonempty S]

/-- For a Kolmogorov diffusion under the standing assumptions, on a nonempty face and a
closed box of nonnegative radius in log coordinates, the expected log-coordinate payoff at
any time `0 < T ≤ 1` differs by at most `C √T` from its Gaussian average with covariance
frozen at the starting point and scaled by `T`. One constant works for every start in the
box and all continuous compactly supported payoffs of absolute value at most one. -/
public theorem one_step (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    {R : ℝ} (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ≥0, 0 < T → T ≤ 1 → ∀ x ∈ box S R,
      ∀ (f : (S → ℝ) → ℝ), Continuous f → HasCompactSupport f → (∀ z, |f z| ≤ 1) →
        |(∫ ω, f (chart S (ω T)) ∂P x) -
          ∫ z, f (chart S x + √(T : ℝ) • z) * density (noise S d (chart S x)) 1 0 z| ≤
            C * √(T : ℝ) := by
  have := hp.probability
  obtain ⟨a, K, L, hk, hK, hmem, hl, hlip, ha, hb⟩ := extend S hd (show 0 ≤ R + 1 by positivity)
  obtain ⟨B, hb₀, e⟩ := stop_box hd hp S R
  obtain ⟨C, hc, h⟩ := stopped_average hd hp hk hK hmem hl hlip ha hb
  obtain ⟨D, hd₀, p⟩ := average_error hk hK hmem hl hlip
  refine ⟨(1 + (1 + D * 2)) * B + (2 * C + D), by positivity, ?_⟩
  intro T ht ht' x hx f hf hs hf'
  have ht1 : (T : ℝ) ≤ 1 := by exact_mod_cast ht'
  have hz : a (chart S x) = noise S d (chart S x) := by
    apply ha
    rw [mem_closedBall, dist_zero_right]
    exact (mem_box.mp hx).2.trans (le_add_of_nonneg_right one_pos.le)
  obtain ⟨τ, hτ, hτT, _, hτx⟩ := e T
  obtain ⟨hstay, hprob⟩ := hτx x hx
  let E := {ω | τ ω < T}
  let Y := fun (u : ℝ) ω => average a f (√(u - τ ω)) (chart S (ω (τ ω)))
  let g := fun u : ℝ => ∫ z, f (chart S x + √u • z) * density (a (chart S x)) 1 0 z
  have he : MeasurableSet E := by
    have h' := (trajectoryFiltration.le T) _ (hτ.measurableSet_lt T)
    simpa only [E, WithTop.coe_lt_coe] using h'
  have hm : Measurable (fun ω : Trajectory => f (chart S (ω T))) :=
    hf.measurable.comp ((measurable_chart S).comp (continuous_eval_const T).measurable)
  have hg : Continuous g := (continuous_rescaled (hK _ (hmem (chart S x))) hf hf'
    (chart S x)).comp continuous_sqrt
  have hi : ∀ u > (T : ℝ), Integrable (Y u) (P x) ∧
      |(∫ ω, Y u ω ∂P x) - g u| ≤ (2 * C + D) * √u := by
    intro u hu
    have he := h x T u hu τ hτ hτT hstay f hf hs hf'
    have hp' := (p (√u) (sqrt_pos.mpr (T.coe_nonneg.trans_lt hu)) (chart S x) f hf hf').1
    rw [add_mul]
    exact ⟨he.1, (abs_sub_le _ (average a f (√u) (chart S x)) _).trans
      (add_le_add he.2 hp')⟩
  have hy : ∀ u ∈ Ioo (T : ℝ) 2, ∀ ω, |Y u ω| ≤ 1 + D * 2 := by
    intro u hu ω
    have h₀ : 0 < u - τ ω := sub_pos.mpr ((NNReal.coe_le_coe.mpr (hτT ω)).trans_lt hu.1)
    refine (p _ (sqrt_pos.mpr h₀) (chart S (ω (τ ω))) f hf hf').2.trans ?_
    have h₂ : √(u - τ ω) ≤ 2 := (sqrt_le_iff.mpr ⟨by norm_num, by
      linarith [hu.2, (τ ω).coe_nonneg]⟩)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hd₀)
  have hlim : ∀ ω ∉ E, Tendsto (Y · ω) (𝓝[>] (T : ℝ)) (𝓝 (f (chart S (ω T)))) := by
    intro ω hω
    have e' : τ ω = T := le_antisymm (hτT ω) (not_lt.mp hω)
    have h₀ : Tendsto (fun u : ℝ => u) (𝓝[>] (T : ℝ)) (𝓝 (T : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hr' : Tendsto (fun u : ℝ => √(u - T)) (𝓝[>] (T : ℝ)) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (h₀.sub_const (T : ℝ)).sqrt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu using sqrt_pos.mpr (sub_pos.mpr hu)
    simp only [Y, e']
    exact (terminal hk hK hmem hl hlip hf hf' (chart S (ω T))).comp hr'
  have r := remove_stop (μ := P x) he hm (fun _ => hf' _) ht1 (by positivity) g
    hg.continuousAt hi hy hlim
  rw [← hz]
  refine r.trans ?_
  have hT : (T : ℝ) ≤ √(T : ℝ) := by
    rw [le_sqrt T.coe_nonneg T.coe_nonneg]
    exact pow_le_of_le_one T.coe_nonneg ht1 (by decide)
  rw [add_mul ((1 + (1 + D * 2)) * B), mul_assoc (1 + (1 + D * 2))]
  exact add_le_add (mul_le_mul_of_nonneg_left (hprob.trans
    (mul_le_mul_of_nonneg_left hT hb₀)) (by positivity)) le_rfl

end WantedExt.Biology.StochasticRockPaperScissorsWanted.Face
