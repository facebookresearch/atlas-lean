/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.InputToStateStability.Feedback
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction to a smooth robust converse

A continuous positive-definite rate may decrease to zero at infinity. A smooth change
of energy improves this to class K∞. Near zero we minorize the rate using a compact
minimum. Farther out we majorize the required ratio by the derivative of the change
of energy. The feedback inequality then yields the implication form.

The robust converse for a singleton invariant set and a Euclidean unit ball of parameters
corresponds to Lin, Sontag and Wang (1996), Definition 2.6 and Theorem 2.9, pp. 127–128.
The final module proves this version from finite-segment hypotheses.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory InnerProductSpace Metric WantedExt.Physics
open scoped ContDiff Interval NNReal

namespace InputToStateStability

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma classKInf_lower_near_zero {q : ℝ → ℝ}
    (hc : ContinuousOn q (Ici 0)) (hz : q 0 = 0) (hp : ∀ r > 0, 0 < q r) :
    ∃ a, IsClassKInf a ∧ ∀ r ∈ Icc (0 : ℝ) 1, a r ≤ q r := by
  let P := fun r : ℝ => min 1 |r|
  have hP : Continuous P := continuous_const.min continuous_id.abs
  have hPn (r : ℝ) : 0 ≤ P r := le_min zero_le_one (abs_nonneg _)
  have hPm : MonotoneOn P (Ici 0) := by
    intro r hr s hs hrs
    unfold P
    rw [abs_of_nonneg hr, abs_of_nonneg hs]
    exact min_le_min le_rfl hrs
  let F := fun (r t : ℝ) => q (max t (P r))
  have hF : Continuous (Function.uncurry F) :=
    hc.comp_continuous (continuous_snd.max (hP.comp continuous_fst))
      fun z => (hPn z.1).trans (le_max_right _ _)
  let G := fun r => sInf (F r '' Icc 0 1)
  have hG : Continuous G := isCompact_Icc.continuous_sInf hF
  have hm (r : ℝ) : ∃ t ∈ Icc (P r) 1, G r = q t ∧ ∀ z ∈ Icc (P r) 1, q t ≤ q z := by
    have hFr : Continuous (F r) := hF.comp (.prodMk_right r)
    obtain ⟨u, hu, heq, hle⟩ := isCompact_Icc.exists_sInf_image_eq_and_le
      (nonempty_Icc.mpr zero_le_one) hFr.continuousOn
    refine ⟨max u (P r), ⟨le_max_right _ _, max_le hu.2 (min_le_left _ _)⟩, heq, ?_⟩
    intro z hz
    have h := hle z ⟨(hPn _).trans hz.1, hz.2⟩
    unfold F at h
    rwa [max_eq_left hz.1] at h
  have hmono : MonotoneOn G (Ici 0) := by
    intro r hr s hs hrs
    obtain ⟨u, _, he, hle⟩ := hm r
    obtain ⟨v, hv, he', _⟩ := hm s
    rw [he, he']
    exact hle v ⟨(hPm hr hs hrs).trans hv.1, hv.2⟩
  have hpos (r : ℝ) (hr : 0 < r) : 0 < G r := by
    obtain ⟨u, hu, he, _⟩ := hm r
    rw [he]
    exact hp _ ((lt_min one_pos (abs_pos.mpr hr.ne')).trans_le hu.1)
  have hn (r : ℝ) : 0 ≤ G r := by
    obtain ⟨u, hu, he, _⟩ := hm r
    rw [he]
    rcases ((hPn _).trans hu.1).eq_or_lt with h | h
    · rw [← h, hz]
    · exact (hp _ h).le
  refine ⟨fun r => r * G r, ⟨⟨(continuous_id.mul hG).continuousOn, ?_, by simp,
    fun r hr => mul_nonneg hr (hn _)⟩, ?_⟩, ?_⟩
  · intro r hr s hs hrs
    exact (mul_le_mul_of_nonneg_left (hmono hr hs hrs.le) hr).trans_lt
      (mul_lt_mul_of_pos_right hrs (hpos _ (lt_of_le_of_lt hr hrs)))
  · apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (b / G 1)] with r hr hbr
    exact ((div_le_iff₀ (hpos 1 one_pos)).mp hbr).trans
      (mul_le_mul_of_nonneg_left (hmono zero_le_one (zero_le_one.trans hr) hr)
        (zero_le_one.trans hr))
  · intro r hr
    obtain ⟨u, _, he, hle⟩ := hm r
    have hpr : P r ≤ r := (min_le_right _ _).trans_eq (abs_of_nonneg hr.1)
    exact (mul_le_of_le_one_left (hn _) hr.2).trans (he.trans_le (hle _ ⟨hpr, hr.2⟩))

private lemma smooth_majorizing_primitive (u : ℝ → ℝ) (hu : Continuous u)
    (hn : ∀ t, 0 ≤ u t) :
    ∃ H, ContDiff ℝ ∞ H ∧ IsClassKInf H ∧ ∀ t, 1 + u t ≤ deriv H t := by
  obtain ⟨g, hg, hclose, _⟩ := hu.exists_contDiff_approx ⊤
    (ε := fun _ => (1 : ℝ)) continuous_const (fun _ => one_pos)
  let v := fun y => g y + 2
  have hv : ContDiff ℝ ∞ v := hg.add contDiff_const
  have hge (y : ℝ) : 1 + u y ≤ v y := by
    have h := hclose y
    rw [Real.dist_eq, abs_lt] at h
    unfold v
    linarith only [h.1]
  let H := fun y => ∫ s in (0 : ℝ)..y, v s
  have hder (y : ℝ) : HasDerivAt H (v y) y :=
    intervalIntegral.integral_hasDerivAt_right (hv.continuous.intervalIntegrable _ _)
      hv.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuous.continuousAt
  have heq : deriv H = v := funext fun y => (hder y).deriv
  have hH : ContDiff ℝ ∞ H := contDiff_infty_iff_deriv.mpr
    ⟨fun y => (hder y).differentiableAt, heq.symm ▸ hv⟩
  have hzero : H 0 = 0 := by simp [H]
  have hdiff (r s : ℝ) (hrs : r ≤ s) : s - r ≤ H s - H r := by
    unfold H
    rw [intervalIntegral.integral_interval_sub_left (hv.continuous.intervalIntegrable _ _)
      (hv.continuous.intervalIntegrable _ _)]
    have hle := intervalIntegral.integral_mono_on hrs
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      (hv.continuous.intervalIntegrable _ _)
      (fun y _ => (le_add_of_nonneg_right (hn y)).trans (hge y))
    simpa using hle
  have hid (s : ℝ) (hs : 0 ≤ s) : s ≤ H s := by simpa [hzero] using hdiff 0 s hs
  refine ⟨H, hH, ⟨⟨hH.continuous.continuousOn, ?_, hzero,
    fun r hr => le_trans hr (hid _ hr)⟩, tendsto_atTop.2 ?_⟩, ?_⟩
  · intro r _ s _ hrs
    exact sub_pos.mp ((sub_pos.mpr hrs).trans_le (hdiff _ _ hrs.le))
  · intro b
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (0 : ℝ)] with r hbr hr
    exact hbr.trans (hid r hr)
  · rw [heq]
    exact hge

private lemma classKInf_comp {a b : ℝ → ℝ} (ha : IsClassKInf a) (hb : IsClassKInf b) :
    IsClassKInf (fun r => a (b r)) :=
  ⟨classK_comp ha.1 hb.1, ha.2.comp hb.2⟩

private lemma scale_positive_decay {a₁ q : ℝ → ℝ} (ha₁ : IsClassKInf a₁)
    (hc : ContinuousOn q (Ici 0)) (hz : q 0 = 0) (hp : ∀ r > 0, 0 < q r) :
    ∃ H a, ContDiff ℝ ∞ H ∧ IsClassKInf H ∧ IsClassKInf a ∧
      ∀ r y, 0 ≤ r → a₁ r ≤ y → 0 ≤ deriv H y ∧ a r ≤ deriv H y * q r := by
  obtain ⟨a, ha, hsmall⟩ := classKInf_lower_near_zero hc hz hp
  let F := fun r : ℝ => a (max 0 r) / q (max 1 r)
  have hF : Continuous F := by
    have hnum : Continuous (fun r => a (max 0 r)) :=
      ha.1.1.comp_continuous (continuous_const.max continuous_id) fun _ => le_max_left _ _
    have hden : Continuous (fun r => q (max 1 r)) :=
      hc.comp_continuous (continuous_const.max continuous_id)
        fun _ => zero_le_one.trans (le_max_left _ _)
    exact hnum.div hden fun r => (hp _ (one_pos.trans_le (le_max_left _ _))).ne'
  obtain ⟨B, hB, hmajor⟩ := radial_majorant F hF (by simp [F, ha.1.2.2.1])
  obtain ⟨b, hb, hright⟩ := classKInf_inverse ha₁
  let u := fun y : ℝ => B (b (max 0 y))
  have hBb := classK_comp hB.1 hb
  have hu : Continuous u :=
    hBb.1.comp_continuous (continuous_const.max continuous_id) fun _ => le_max_left _ _
  have hn (y : ℝ) : 0 ≤ u y := hBb.2.2.2 _ (le_max_left _ _)
  obtain ⟨H, hH, hHk, hd⟩ := smooth_majorizing_primitive u hu hn
  refine ⟨H, a, hH, hHk, ha, ?_⟩
  intro r y hr hy
  have h1 := (le_add_of_nonneg_right (hn y)).trans (hd y)
  refine ⟨zero_le_one.trans h1, ?_⟩
  rcases le_total r 1 with h | h
  · have hs := hsmall r ⟨hr, h⟩
    exact hs.trans (le_mul_of_one_le_left ((ha.1.2.2.2 _ hr).trans hs) h1)
  · have hmax := le_max_left (0 : ℝ) y
    have hbr : r ≤ b (max 0 y) := by
      by_contra! hlt
      have hlt' := ha₁.1.2.1 (hb.2.2.2 _ hmax) hr hlt
      rw [hright _ hmax] at hlt'
      exact hlt'.not_ge (hy.trans (le_max_right _ _))
    have hle : F r ≤ u y := by
      have hB' := hmajor r
      rw [Real.norm_eq_abs, abs_of_nonneg hr] at hB'
      exact hB'.trans (hB.1.2.1.monotoneOn hr (hb.2.2.2 _ hmax) hbr)
    unfold F at hle
    rw [max_eq_right hr, max_eq_right h] at hle
    exact (div_le_iff₀ (hp _ (one_pos.trans_le h))).mp
      (hle.trans (le_add_of_nonneg_left zero_le_one |>.trans (hd y)))

/-- A continuous positive-definite radial rate suffices for existence of a smooth
ISS-Lyapunov function with a class K-infinity rate. The energy may change. -/
theorem lyapunov_of_positive_decay (hv : ContDiff ℝ ∞ V)
    {a₁ a₂ q χ : ℝ → ℝ} (ha₁ : IsClassKInf a₁) (ha₂ : IsClassKInf a₂)
    (hc : ContinuousOn q (Ici 0)) (hz : q 0 = 0) (hp : ∀ r > 0, 0 < q r)
    (hχ : IsClassK χ) (hbnd : ∀ x, a₁ ‖x‖ ≤ V x ∧ V x ≤ a₂ ‖x‖)
    (hdecay : ∀ x d, χ ‖d‖ ≤ ‖x‖ → ⟪gradient V x, f (x, d)⟫_ℝ ≤ -q ‖x‖) :
    ∃ W, IsISSLyapunov f W := by
  obtain ⟨H, a, hH, hHk, ha, hscale⟩ := scale_positive_decay ha₁ hc hz hp
  have hpos (x) : 0 ≤ V x := (ha₁.1.2.2.2 _ (norm_nonneg _)).trans (hbnd x).1
  refine ⟨H ∘ V, hH.comp hv, fun x => hHk.1.2.2.2 _ (hpos x),
    _, _, a, χ, classKInf_comp hHk ha₁, classKInf_comp hHk ha₂, ha, hχ, ?_, ?_⟩
  · intro x
    exact ⟨hHk.1.2.1.monotoneOn (ha₁.1.2.2.2 _ (norm_nonneg _)) (hpos x) (hbnd x).1,
      hHk.1.2.1.monotoneOn (hpos x) (ha₂.1.2.2.2 _ (norm_nonneg _)) (hbnd x).2⟩
  · intro x d hxd
    obtain ⟨hd, hle⟩ := hscale _ _ (norm_nonneg _) (hbnd x).1
    rw [inner_gradient_left, fderiv_comp x (hH.differentiable (by simp) _)
      (hv.differentiable (by simp) _), ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul,
      ← inner_gradient_left]
    apply (mul_le_mul_of_nonneg_left (hdecay x d hxd) hd).trans
    rw [mul_neg]
    exact neg_le_neg hle

/-! ## Uniform hypotheses on the feedback family -/

/-- Lipschitz continuity in the state on bounded balls, uniformly in the unit-ball parameter. -/
def UniformStateLipschitz (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ d : EuclideanSpace ℝ (Fin m), ‖d‖ ≤ 1 →
    LipschitzOnWith K (fun x => g (x, d)) (closedBall 0 R)

/-- A single comparison bound on all finite solution segments with unit-ball parameters. -/
def UniformSegmentBound (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ A, IsClassKInf A ∧
  ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
      (x : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ),
    0 ≤ T → UnitSignal d → IsSegment g x₀ d x T → ∀ t ∈ Icc 0 T, ‖x t‖ ≤ A ‖x₀‖

/-- A smooth proper energy with continuous positive-definite decay outside the origin. -/
def RobustLyapunov (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (V : EuclideanSpace ℝ (Fin n) → ℝ) (a₁ a₂ q : ℝ → ℝ),
    ContDiff ℝ ∞ V ∧ IsClassKInf a₁ ∧ IsClassKInf a₂ ∧
    ContinuousOn q (Ici 0) ∧ q 0 = 0 ∧ (∀ r > 0, 0 < q r) ∧
    (∀ x, a₁ ‖x‖ ≤ V x ∧ V x ≤ a₂ ‖x‖) ∧
    ∀ x, x ≠ 0 → ∀ d, ‖d‖ ≤ 1 → ⟪gradient V x, g (x, d)⟫_ℝ ≤ -q ‖x‖

/-- Special case of Lin, Sontag and Wang, SIAM J. Control Optim. 34 (1996),
Theorem 2.9, formulated using finite segments to express uniform stability and attraction. -/
def SmoothRobustConverse (n m : ℕ) : Prop :=
  ∀ g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
    Continuous g → (∀ d, ‖d‖ ≤ 1 → g (0, d) = 0) → UniformStateLipschitz g →
    UniformSegmentBound g → UniformAttraction g → RobustLyapunov g

private lemma feedback_lipschitz_on_state (hf : ContDiff ℝ 1 f)
    {p : ℝ → ℝ} (hp : IsClassK p) (hl : LipschitzOnWith 1 p (Ici 0)) :
    UniformStateLipschitz (feedbackField f p) := by
  intro R hR
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ (max R (p R))) (isCompact_closedBall 0 _)
  refine ⟨K, ?_⟩
  intro d hd
  have hm {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 R) :
      (x, p ‖x‖ • d) ∈ closedBall 0 (max R (p R)) := by
    have hn := hp.2.2.2 _ (norm_nonneg x)
    rw [mem_closedBall_zero_iff, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
    have hxr := mem_closedBall_zero_iff.mp hx
    exact max_le_max hxr ((mul_le_of_le_one_right hn hd).trans
      (hp.2.1.monotoneOn (norm_nonneg _) hR hxr))
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  apply (hK.dist_le_mul _ (hm hx) _ (hm hy)).trans
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  rw [Prod.dist_eq]
  apply max_le le_rfl
  change dist (p ‖x‖ • d) (p ‖y‖ • d) ≤ dist x y
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
  apply (mul_le_of_le_one_right dist_nonneg hd).trans
  apply (hl.dist_le_mul _ (norm_nonneg x) _ (norm_nonneg y)).trans
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  exact abs_norm_sub_norm_le x y

/-- Normalize the input and then rescale the energy. -/
theorem feedback_lyapunov_to_iss_lyapunov (hf0 : f (0, 0) = 0)
    {p : ℝ → ℝ} (hp : IsClassKInf p) (h : RobustLyapunov (feedbackField f p)) :
    ∃ W, IsISSLyapunov f W := by
  obtain ⟨V, a₁, a₂, q, hv, ha₁, ha₂, hc, hz, hq, hbnd, hdecay⟩ := h
  obtain ⟨χ, hχ, hright⟩ := classKInf_inverse hp
  apply lyapunov_of_positive_decay hv ha₁ ha₂ hc hz hq hχ hbnd
  intro x d hxd
  have hdp : ‖d‖ ≤ p ‖x‖ := (hright _ (norm_nonneg _)).symm.le.trans
    (hp.1.2.1.monotoneOn (hχ.2.2.2 _ (norm_nonneg _)) (norm_nonneg _) hxd)
  by_cases hx : x = 0
  · subst x
    rw [norm_zero, hp.1.2.2.1] at hdp
    have hd : d = 0 := norm_le_zero_iff.mp hdp
    simp [hd, hf0, hz]
  · have hpos : 0 < p ‖x‖ := by
      rw [← hp.1.2.2.1]
      exact hp.1.2.1 self_mem_Ici (norm_nonneg _) (norm_pos_iff.mpr hx)
    have he : ‖(p ‖x‖)⁻¹ • d‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos,
        mul_one]
      exact hdp
    simpa only [feedbackField, smul_inv_smul₀ hpos.ne'] using hdecay x hx _ he

/-- Reduce necessity to the smooth robust converse. -/
theorem iss_to_lyapunov_of_robust_converse (hrob : SmoothRobustConverse n m)
    (hf : ContDiff ℝ 1 f) (hf0 : f (0, 0) = 0) (h : IsInputToStateStable f) :
    ∃ W, IsISSLyapunov f W := by
  obtain ⟨p, A, β, hp, hl, hA, hβ, hdecay⟩ := iss_feedback_decay hf h
  have hg : Continuous (feedbackField f p) :=
    hf.continuous.comp (continuous_fst.prodMk
      ((hp.1.1.comp_continuous continuous_fst.norm fun _ => norm_nonneg _).smul continuous_snd))
  have hg0 : ∀ d, ‖d‖ ≤ 1 → feedbackField f p (0, d) = 0 := by
    intro d _
    simp [feedbackField, hp.1.2.2.1, hf0]
  have hbound : UniformSegmentBound (feedbackField f p) :=
    ⟨A, hA, fun x₀ d x T hT hd hx t ht => (hdecay x₀ d x T hT hd hx t ht).1⟩
  exact feedback_lyapunov_to_iss_lyapunov hf0 hp
    (hrob _ hg hg0 (feedback_lipschitz_on_state hf hp.1 hl) hbound
      (feedback_uniform_attraction hβ hdecay))

end InputToStateStability
