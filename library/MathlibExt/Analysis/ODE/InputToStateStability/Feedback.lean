/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.InputToStateStability.Existence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small feedback and uniform attraction

A finite input segment extends by zero. Uniqueness transfers the ISS estimate to the
original segment. For gains `β` and `γ`, put `A r = 2 * β r 0 + r`. The inverse of
`s ↦ A (4 * γ s) + s` is a 1-Lipschitz amplitude for unit-ball feedback. The input
term is then bounded by a quarter of the initial radius, so the radius halves after a
uniform delay. Compare Sontag and Wang (1995), Lemma 2.12, pp. 357–358.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory InnerProductSpace Metric WantedExt.Physics
open scoped ContDiff Interval NNReal

namespace InputToStateStability

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {d : ℝ → EuclideanSpace ℝ (Fin m)}
  {x : ℝ → EuclideanSpace ℝ (Fin n)}

/-- The integral equation and its integrability on every prefix of a finite interval. -/
def IsSegment (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T,
    IntervalIntegrable (fun s => f (x s, d s)) volume 0 t ∧
    x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s, d s)

theorem segment_of_solution (hx : IsCaratheodorySolution f x₀ d x) (T : ℝ) :
    IsSegment f x₀ d x T :=
  ⟨hx.2.1.mono Icc_subset_Ici_self, fun t ht =>
    ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hx.2.2.1 _ ht.1),
      hx.2.2.2.1 t ht.1⟩⟩

/-- Almost-everywhere equality of bounded inputs gives equality of segments. -/
theorem segment_unique (hf : ContDiff ℝ 1 f)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {e : ℝ → EuclideanSpace ℝ (Fin m)}
    {T D : ℝ} (hT : 0 ≤ T) (hx : IsSegment f x₀ d x T) (hy : IsSegment f x₀ e y T)
    (hd : ∀ᵐ s ∂volume, s ∈ Ioc 0 T → ‖d s‖ ≤ D)
    (he : ∀ᵐ s ∂volume, s ∈ Ioc 0 T → e s = d s) : EqOn x y (Icc 0 T) := by
  obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn hx.1).union
    (isCompact_Icc.image_of_continuousOn hy.1)).isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ (max R D)) (isCompact_closedBall 0 _)
  let a := (K : ℝ) + 1
  have ha : (K : ℝ) < a := lt_add_one _
  have hp : 0 < a := K.coe_nonneg.trans_lt ha
  let W := fun s => (Real.exp (a * s))⁻¹ * dist (x s) (y s)
  have hc : ContinuousOn W (Icc 0 T) := by
    have hE : Continuous (fun s => Real.exp (a * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact (hE.inv₀ (fun _ => (Real.exp_pos _).ne')).continuousOn.mul
      (continuous_dist.comp_continuousOn (hx.1.prodMk hy.1))
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc
  have hmax (s : ℝ) (hs : s ∈ Icc 0 T) : W s ≤ W t := hm hs
  have hn : 0 ≤ W t := mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) dist_nonneg
  have hle : W t ≤ (K : ℝ) * W t / a := by
    change (Real.exp (a * t))⁻¹ * dist (x t) (y t) ≤ _
    rw [(hx.2 t ht).2, (hy.2 t ht).2, dist_add_left, dist_eq_norm,
      ← intervalIntegral.integral_sub (hx.2 t ht).1 (hy.2 t ht).1]
    apply weighted_integral hp (mul_nonneg K.coe_nonneg hn) ht.1
    filter_upwards [hd, he] with s hds hes hs
    have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hs'' := mem_Icc_of_Ioc hs'
    have hxr := mem_closedBall_zero_iff.mp (hR (.inl (mem_image_of_mem x hs'')))
    have hyr := mem_closedBall_zero_iff.mp (hR (.inr (mem_image_of_mem y hs'')))
    rw [← dist_eq_norm, hes hs']
    apply (hK.dist_le_mul _ (mem_closedBall_zero_iff.mpr ?_) _
      (mem_closedBall_zero_iff.mpr ?_)).trans
    · rw [Prod.dist_eq, mul_assoc]
      simp only [dist_self, max_eq_left dist_nonneg]
      apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
      rw [mul_comm]
      exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp (hmax _ hs'')
    · rw [Prod.norm_def]
      exact max_le_max hxr (hds hs')
    · rw [Prod.norm_def]
      exact max_le_max hyr (hds hs')
  have hz : W t ≤ 0 := by
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right ha h
    linarith only [hlt, (le_div_iff₀ hp).mp hle]
  intro s hs
  have hs0 := (inv_mul_le_iff₀ (Real.exp_pos _)).mp ((hmax _ hs).trans hz)
  simpa using hs0

/-- The finite-time form of the stability estimate includes no global existence clause.
It permits an arbitrary essentially bounded input on the segment. -/
def HasSegmentEstimate (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
      (x : ℝ → EuclideanSpace ℝ (Fin n)) (T D : ℝ),
    0 ≤ T → 0 ≤ D → IsSegment f x₀ d x T → AEStronglyMeasurable d (volume.restrict (Ioc 0 T)) →
    (∀ᵐ s ∂volume, s ∈ Ioc 0 T → ‖d s‖ ≤ D) →
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ β ‖x₀‖ t + γ D

/-- Extend an input by zero to apply ISS up to the end of a segment. -/
theorem iss_segment_estimate (hf : ContDiff ℝ 1 f) (h : IsInputToStateStable f) :
    ∃ β γ, IsClassKL β ∧ IsClassK γ ∧ HasSegmentEstimate f β γ := by
  obtain ⟨β, γ, hβ, hγ, hest⟩ := h
  refine ⟨β, γ, hβ, hγ, ?_⟩
  intro x₀ d x T D hT hD hx hdm hd t ht
  let e := (Ioc 0 T).indicator d
  have hem : AEStronglyMeasurable e volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hdm
  have he : eLpNorm e ⊤ (volume.restrict (Ici 0)) ≤ ENNReal.ofReal D := by
    rw [eLpNorm_exponent_top hem.restrict]
    apply eLpNormEssSup_le_of_ae_bound
    apply (ae_restrict_iff' measurableSet_Ici).mpr
    filter_upwards [hd] with s hs _
    by_cases hI : s ∈ Ioc 0 T
    · simpa only [e, indicator_of_mem hI] using hs hI
    · simpa only [e, indicator_of_notMem hI, norm_zero] using hD
  have he' : MemLp e ⊤ (volume.restrict (Ici 0)) := he.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨⟨y, hy⟩, hbound⟩ := hest x₀ e he'
  have heq := segment_unique hf hT hx (segment_of_solution hy T) hd
    (.of_forall fun _ hI => indicator_of_mem hI d)
  rw [heq ht]
  apply (hbound y hy _ ht.1).trans
  apply add_le_add le_rfl
  apply hγ.2.1.monotoneOn ENNReal.toReal_nonneg hD
  simpa only [ENNReal.toReal_ofReal hD] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

/-! ## ISS implies uniform attraction of a family of systems with small feedback -/

/-- A measurable parameter signal taking values almost everywhere in the closed unit ball. -/
def UnitSignal (d : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  AEStronglyMeasurable d volume ∧ ∀ᵐ t ∂volume, ‖d t‖ ≤ 1

theorem UnitSignal.shift (hd : UnitSignal d) (τ : ℝ) :
    UnitSignal (fun t => d (τ + t)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) τ).quasiMeasurePreserving
  exact ⟨hd.1.comp_quasiMeasurePreserving h, h.ae hd.2⟩

theorem IsSegment.shift {T τ : ℝ} (hx : IsSegment f x₀ d x T) (hτ : τ ∈ Icc 0 T) :
    IsSegment f (x τ) (fun s => d (τ + s)) (fun s => x (τ + s)) (T - τ) := by
  have hm : MapsTo (fun s => τ + s) (Icc 0 (T - τ)) (Icc 0 T) := by
    intro s hs
    exact ⟨add_nonneg hτ.1 hs.1, by linarith only [hs.2]⟩
  refine ⟨hx.1.comp (continuous_const.add continuous_id).continuousOn hm, ?_⟩
  intro t ht
  let F := fun s => f (x s, d s)
  have hi : IntervalIntegrable F volume τ (τ + t) :=
    (hx.2 τ hτ).1.symm.trans (hx.2 _ (hm ht)).1
  constructor
  · simpa only [sub_self, add_sub_cancel_left] using hi.comp_add_left τ
  · change x (τ + t) = x τ + ∫ s in (0 : ℝ)..t, F (τ + s)
    rw [intervalIntegral.integral_comp_add_left F, add_zero, (hx.2 τ hτ).2, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (hx.2 τ hτ).1 hi]
    exact (hx.2 _ (hm ht)).2

private lemma classK_add_id_inf {a : ℝ → ℝ} (ha : IsClassK a) :
    IsClassKInf (fun r => a r + r) := by
  refine ⟨classK_add_id ha, tendsto_atTop.2 ?_⟩
  intro b
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (0 : ℝ)] with r hr hr0
  exact le_add_of_nonneg_of_le (ha.2.2.2 _ hr0) hr

private lemma classKInf_inverse_growth {a b : ℝ → ℝ} (ha : IsClassKInf a)
    (hb : IsClassK b) (h : ∀ r ∈ Ici 0, a (b r) = r) : IsClassKInf b := by
  refine ⟨hb, tendsto_atTop.2 ?_⟩
  intro y
  have h0 := le_max_right y (0 : ℝ)
  filter_upwards [eventually_ge_atTop (a (max y 0)), eventually_ge_atTop (0 : ℝ)] with r hr hr0
  apply (le_max_left y 0).trans
  by_contra! hlt
  have he := ha.1.2.1 (hb.2.2.2 _ hr0) h0 hlt
  rw [h _ hr0] at he
  exact he.not_ge hr

private lemma feedback_lipschitz {u p : ℝ → ℝ} (hu : IsClassK u)
    (hp : IsClassK p) (he : ∀ s ∈ Ici 0, u (p s) + p s = s) :
    LipschitzOnWith 1 p (Ici 0) := by
  have h (s : ℝ) (hs : s ∈ Ici 0) (t : ℝ) (ht : t ∈ Ici 0) (hst : s ≤ t) :
      dist (p s) (p t) ≤ dist s t := by
    have hle := hp.2.1.monotoneOn hs ht hst
    have hm := hu.2.1.monotoneOn (hp.2.2.2 _ hs) (hp.2.2.2 _ ht) hle
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle),
      abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith only [hm, he _ hs, he _ ht]
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro s hs t ht
  rw [NNReal.coe_one, one_mul]
  rcases le_total s t with hst | hst
  · exact h s hs t ht hst
  · rw [dist_comm, dist_comm s t]
    exact h t ht s hs hst

/-- The input amplitude is at most `p ‖x‖` for parameters in the unit ball. -/
def feedbackField (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) (p : ℝ → ℝ) :=
  fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
    f (z.1, p ‖z.1‖ • z.2)

/-- A uniform bound on the whole segment and a one-step estimate for restarting. -/
def HasFeedbackDecay (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) (A : ℝ → ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
      (x : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ),
    0 ≤ T → UnitSignal d → IsSegment g x₀ d x T →
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ A ‖x₀‖ ∧ ‖x t‖ ≤ β ‖x₀‖ t + ‖x₀‖ / 4

/-- Choose a Lipschitz feedback amplitude with a uniform one-step gain. -/
theorem iss_feedback_decay (hf : ContDiff ℝ 1 f) (h : IsInputToStateStable f) :
    ∃ (p A : ℝ → ℝ) (β : ℝ → ℝ → ℝ),
      IsClassKInf p ∧ LipschitzOnWith 1 p (Ici 0) ∧ IsClassKInf A ∧ IsClassKL β ∧
      HasFeedbackDecay (feedbackField f p) A β := by
  obtain ⟨β, γ, hβ, hγ, hest⟩ := iss_segment_estimate hf h
  let A := fun r => 2 * β r 0 + r
  have hA : IsClassKInf A :=
    classK_add_id_inf (classK_scale (hβ.1 0 self_mem_Ici) (by norm_num : (0 : ℝ) < 2))
  let u := fun s => A (4 * γ s)
  have hu : IsClassK u := classK_comp hA.1 (classK_scale hγ (by norm_num : (0 : ℝ) < 4))
  obtain ⟨p, hp, hright⟩ := classKInf_inverse (classK_add_id_inf hu)
  have hpInf := classKInf_inverse_growth (classK_add_id_inf hu) hp hright
  refine ⟨p, A, β, hpInf, feedback_lipschitz hu hp hright, hA, hβ, ?_⟩
  intro x₀ d x T hT hd hx t ht
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hx.1.norm
  have hmax (z : ℝ) (hz : z ∈ Icc 0 T) : ‖x z‖ ≤ ‖x s‖ := hm hz
  let e := fun z => p ‖x z‖ • d z
  have hpc : ContinuousOn (fun z => p ‖x z‖) (Ioc 0 T) :=
    hp.1.comp (hx.1.norm.mono Ioc_subset_Icc_self) fun _ _ => norm_nonneg _
  have hem : AEStronglyMeasurable e (volume.restrict (Ioc 0 T)) :=
    (hpc.aestronglyMeasurable measurableSet_Ioc).smul hd.1.restrict
  have he : ∀ᵐ z ∂volume, z ∈ Ioc 0 T → ‖e z‖ ≤ p ‖x s‖ := by
    filter_upwards [hd.2] with z hz hzI
    have hn := hp.2.2.2 _ (norm_nonneg (x z))
    unfold e
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
    exact (mul_le_of_le_one_right hn hz).trans
      (hp.2.1.monotoneOn (norm_nonneg _) (norm_nonneg _) (hmax _ (mem_Icc_of_Ioc hzI)))
  have hpos := hp.2.2.2 _ (norm_nonneg (x s))
  have hb := hest x₀ e x T _ hT hpos hx hem he
  have hupper : A (4 * γ (p ‖x s‖)) ≤ ‖x s‖ := by
    change u (p ‖x s‖) ≤ ‖x s‖
    exact (le_add_of_nonneg_right hpos).trans (hright _ (norm_nonneg _)).le
  have hγ0 := hγ.2.2.2 _ hpos
  have hbound : ‖x s‖ ≤ A ‖x₀‖ := by
    have haux := (hβ.1 0 self_mem_Ici).2.2.2 _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hγ0)
    have hzero := hβ.2.2 _ (norm_nonneg x₀) self_mem_Ici hs.1 hs.1
    have hs' := hb s hs
    unfold A at hupper ⊢
    linarith only [haux, hzero, hupper, hs', norm_nonneg x₀, norm_nonneg (x s)]
  have hgain : 4 * γ (p ‖x s‖) ≤ ‖x₀‖ := by
    by_contra! hlt
    exact (hA.1.2.1 (norm_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hγ0) hlt).not_ge
      (hupper.trans hbound)
  exact ⟨(hmax t ht).trans hbound, by linarith only [hb t ht, hgain]⟩

/-- Uniform entry into each smaller ball after a delay depending only on the two radii. -/
def UniformAttraction (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε →
    ∃ τ : ℝ, 0 ≤ τ ∧
    ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
        (x : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ),
      ‖x₀‖ ≤ R → 0 ≤ T → UnitSignal d → IsSegment g x₀ d x T →
      ∀ t ∈ Icc τ T, ‖x t‖ < ε

/-- Restart successive segments to halve the radius repeatedly. -/
theorem feedback_uniform_attraction {A : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : IsClassKL β) (h : HasFeedbackDecay f A β) : UniformAttraction f := by
  intro R ε hR hε
  let r := fun k : ℕ => R * (1 / 2 : ℝ) ^ k
  have hr (k : ℕ) : 0 < r k := mul_pos hR (pow_pos (by norm_num) _)
  have step (k : ℕ) : ∃ τ : ℝ, 0 ≤ τ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
          (x : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ),
        ‖x₀‖ ≤ R → 0 ≤ T → UnitSignal d → IsSegment f x₀ d x T →
        ∀ t ∈ Icc τ T, ‖x t‖ ≤ r k := by
    induction k with
    | zero =>
      have hlim := (hβ.2.1 R hR.le).eventually (gt_mem_nhds (show 0 < R / 4 by positivity))
      obtain ⟨τ, htau⟩ := eventually_atTop.1 (hlim.and (eventually_ge_atTop (0 : ℝ)))
      have hτ := (htau τ le_rfl).2
      refine ⟨τ, hτ, ?_⟩
      intro x₀ d x T hx₀ hT hd hx t ht
      have ht0 := hτ.trans ht.1
      have hmajor := (hβ.1 t ht0).2.1.monotoneOn (norm_nonneg _) hR.le hx₀
      have hst := (h x₀ d x T hT hd hx t ⟨ht0, ht.2⟩).2
      simp only [r, pow_zero, mul_one]
      linarith only [hst, hmajor, (htau t ht.1).1, hx₀, hR]
    | succ k ih =>
      obtain ⟨τ, hτ, hτ'⟩ := ih
      have hlim := (hβ.2.1 (r k) (hr k).le).eventually
        (gt_mem_nhds (show 0 < r k / 4 from div_pos (hr k) (by norm_num)))
      obtain ⟨b, hb⟩ := eventually_atTop.1 (hlim.and (eventually_ge_atTop (0 : ℝ)))
      have hb0 := (hb b le_rfl).2
      refine ⟨τ + b, add_nonneg hτ hb0, ?_⟩
      intro x₀ d x T hx₀ hT hd hx t ht
      have hτT := (le_add_of_nonneg_right hb0).trans (ht.1.trans ht.2)
      have hτx := hτ' x₀ d x T hx₀ hT hd hx τ ⟨le_rfl, hτT⟩
      have hbt : b ≤ t - τ := by linarith only [ht.1]
      have ht0 := hb0.trans hbt
      have hseg := hx.shift ⟨hτ, hτT⟩
      have hst := (h (x τ) _ _ _ (sub_nonneg.mpr hτT) (hd.shift τ) hseg (t-τ)
        ⟨ht0, by linarith only [ht.2]⟩).2
      rw [add_sub_cancel] at hst
      have hmajor := (hβ.1 (t - τ) ht0).2.1.monotoneOn (norm_nonneg _) (hr k).le hτx
      have hnext : r (k+1) = r k / 2 := by unfold r; rw [pow_succ]; ring
      rw [hnext]
      linarith only [hst, hmajor, (hb _ hbt).1, hτx]
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul R
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨τ, hτ, hτ'⟩ := step k
  exact ⟨τ, hτ, fun x₀ d x T hx₀ hT hd hx t ht =>
    (hτ' x₀ d x T hx₀ hT hd hx t ht).trans_lt hk⟩

end InputToStateStability
