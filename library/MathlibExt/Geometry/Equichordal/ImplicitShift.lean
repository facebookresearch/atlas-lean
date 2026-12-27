/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Equichordal.Reference
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

/-!
# Inverting the implicit change of slope

Schwarz–Pick relative to a single point that loses height bounds all preimages of bounded
sets of shifts in the upper half-plane. The image there is consequently closed as well as
open. Regularity and uniqueness allow the local inverse functions to be used globally.
-/

open Complex Filter Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate

namespace MathlibExt.Geometry.Equichordal

noncomputable section

local notation "U" => upperHalfPlaneSet

section Inversion

variable {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F U) (hm : MapsTo F U U)
    (loss : ∀ M : ℝ, ∃ a ∈ U, M + (F a).im < a.im)

include hd hm loss

private lemma preimage_bound (L : ℝ) : ∃ B : ℝ, ∀ w ∈ U, w - F w ∈ U →
    ‖w - F w‖ ≤ L → ‖w‖ ≤ B := by
  obtain ⟨a, ha, h⟩ := loss 0
  rw [zero_add] at h
  have ha' : 0 < a.im := ha
  have hfa : 0 < (F a).im := hm ha
  let r := √((F a).im / a.im)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using (div_lt_one ha').mpr h)
  refine ⟨(L + ‖F a‖ + r * ‖a‖) / (1 - r), ?_⟩
  intro w hw hz hL
  have hw' : 0 < w.im := hw
  have hf : (F w).im ≤ w.im := (sub_pos.mp (by rw [← sub_im]; exact hz)).le
  have hle : ‖F w - F a‖ ≤ r * ‖w - a‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, show r ^ 2 = _ from Real.sq_sqrt (div_pos hfa ha').le,
      div_mul_eq_mul_div, le_div_iff₀ ha']
    apply le_of_mul_le_mul_left _ hw'
    have hp := halfPlane_pick hd hm hw ha
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hfa.le)
      (sq_nonneg ‖w - a‖)
    linarith only [hp, hb]
  rw [le_div_iff₀ (sub_pos.mpr hr1)]
  linarith only [hle, hL, norm_le_norm_sub_add w (F w), norm_le_norm_sub_add (F w) (F a),
    mul_le_mul_of_nonneg_left (norm_sub_le w a) hr]

private lemma image_eq : U ⊆ (fun w => w - F w) '' U := by
  let f w := w - F w
  let s := f '' U ∩ U
  have ho : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨⟨w, hw, rfl⟩, hz⟩
    have hf : AnalyticAt ℂ f w := analyticAt_id.sub (hd.analyticOnNhd isOpen_upperHalfPlaneSet w hw)
    have hreg : deriv f w ≠ 0 := shift_regular hd hm (le_of_lt hz) hw rfl (loss _)
    refine inter_mem ?_ (isOpen_upperHalfPlaneSet.mem_nhds hz)
    rw [← hf.hasStrictDerivAt.map_nhds_eq hreg]
    exact image_mem_map (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have hc : closure s ∩ U ⊆ s := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨t, ht, ht'⟩ := mem_closure_iff_seq_limit.mp hz
    choose w hw he using fun n => (ht n).1
    obtain ⟨L, hL⟩ := (isBounded_range_of_tendsto t ht').exists_norm_le
    obtain ⟨B, hB⟩ := preimage_bound hd hm loss L
    have hb (n) : w n ∈ closedBall (0 : ℂ) B := by
      apply mem_closedBall_zero_iff.mpr
      apply hB _ (hw n)
      · change f (w n) ∈ U
        rw [he n]
        exact (ht n).2
      · exact hL _ ⟨n, (he n).symm⟩
    obtain ⟨b, _, φ, hφ, hb'⟩ := (isCompact_closedBall 0 B).tendsto_subseq hb
    have hlim := ht'.comp hφ.tendsto_atTop
    have hu : b ∈ U := by
      refine lt_of_lt_of_le hz' (le_of_tendsto_of_tendsto
        (continuous_im.continuousAt.tendsto.comp hlim)
        (continuous_im.continuousAt.tendsto.comp hb') (Eventually.of_forall ?_))
      intro n
      change (t (φ n)).im ≤ (w (φ n)).im
      rw [← he]
      exact sub_le_self _ (le_of_lt (hm (hw _)))
    have hfb : ContinuousAt f b := continuousAt_id.sub
      (hd.continuousOn.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds hu))
    exact ⟨⟨b, hu, tendsto_nhds_unique_of_eventuallyEq (hfb.tendsto.comp hb') hlim
      (Eventually.of_forall fun n => he (φ n))⟩, hz'⟩
  obtain ⟨a, ha, h⟩ := loss 0
  have hfa : f a ∈ U := by
    rw [zero_add] at h
    exact sub_pos.mpr h
  exact (convex_halfSpace_im_gt 0).isPreconnected.subset_of_closure_inter_subset ho
    ⟨f a, hfa, ⟨a, ha, rfl⟩, hfa⟩ hc |>.trans inter_subset_left

private lemma inverse_hol : ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u U ∧
    ∀ z ∈ U, u z ∈ U ∧ u z - F (u z) = z := by
  let f w := w - F w
  have hex (z : ℂ) : ∃ w, z ∈ U → w ∈ U ∧ f w = z := by
    by_cases hz : z ∈ U
    · obtain ⟨w, hw, he⟩ := image_eq hd hm loss hz
      exact ⟨w, fun _ => ⟨hw, he⟩⟩
    exact ⟨0, fun h => (hz h).elim⟩
  choose u hu using hex
  refine ⟨u, ?_, hu⟩
  intro z hz
  obtain ⟨hw, he⟩ := hu z hz
  have hf : AnalyticAt ℂ f (u z) :=
    analyticAt_id.sub (hd.analyticOnNhd isOpen_upperHalfPlaneSet _ hw)
  have hreg : deriv f (u z) ≠ 0 := shift_regular hd hm (le_of_lt hz) hw he (loss _)
  have heq : (u ∘ f) =ᶠ[𝓝 (u z)] id := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw,
      hf.continuousAt.eventually (isOpen_upperHalfPlaneSet.mem_nhds (he.symm ▸ hz))] with w h₁ h₂
    exact shift_unique hd hm h₂ (hu _ h₂).1 h₁ (hu _ h₂).2 rfl
  have ha := hf.analyticAt_localInverse hreg
  rw [← he]
  apply ha.congr
  rw [← hf.hasStrictDerivAt.map_nhds_eq hreg, EventuallyEq, eventually_map]
  exact (hf.hasStrictDerivAt.eventually_left_inverse hreg).and heq |>.mono
    fun _ h => h.1.trans h.2.symm

end Inversion

/-- For every real `p`, the axis height of `G` is `-Im(G(ip))`. -/
@[expose] public def height (G : ℂ → ℂ) (p : ℝ) := -(G (I * p)).im

/-- `N` is holomorphic on the upper half-plane and commutes there with reflection across
the imaginary axis. For each upper-half-plane `z`, `z + 1/N(z)` is in the upper half-plane
and `W(z + 1/N(z)) = N(z)`. -/
public structure Transforms (W N : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ N U
  symm : ∀ z ∈ U, N (-conj z) = -conj (N z)
  rel : ∀ z ∈ U, z + (N z)⁻¹ ∈ U ∧ W (z + (N z)⁻¹) = N z

variable {A m : ℝ} {W N : ℂ → ℂ}

/-- For an admissible function of mass greater than one, the height lost under the
reciprocal map is unbounded above in the upper half-plane. -/
public lemma Admissible.loss (h : Admissible A m W) (hm : 1 < m) (M : ℝ) :
    ∃ a ∈ U, M + ((W a)⁻¹).im < a.im := by
  have hm' : 0 < m := one_pos.trans hm
  have hpos : 0 < 1 - m⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hm)
  have ht : Tendsto (fun p : ℝ => p * (1 - (p * height W p)⁻¹)) atTop atTop :=
    tendsto_id.atTop_mul_pos hpos (tendsto_const_nhds.sub (h.mass.inv₀ hm'.ne'))
  obtain ⟨p, hp, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (eventually_gt_atTop M))).exists
  have hu : I * p ∈ U := by simpa [upperHalfPlaneSet] using hp
  refine ⟨I * p, hu, ?_⟩
  rw [h.axis hp, inv_neg, mul_inv, inv_I, ← ofReal_inv, neg_mul, neg_neg, I_mul_im,
    ofReal_re, I_mul_im, ofReal_re]
  change M < p * (1 - (p * height W p)⁻¹) at he
  rw [mul_sub, mul_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at he
  exact lt_sub_iff_add_lt.mp he

/-- Every admissible function of mass greater than one admits a holomorphic shift. -/
public lemma Admissible.transform (h : Admissible A m W) (hm : 1 < m) :
    ∃ N, Transforms W N := by
  let F (w : ℂ) := (W w)⁻¹
  have hl {v : ℂ} (hv : v ∈ U) := h.low (one_pos.trans hm) hv
  have hn (v) (hv : v ∈ U) : W v ≠ 0 := fun e => (hl hv).ne (congrArg im e)
  have hd : DifferentiableOn ℂ F U := fun v hv =>
    ((h.hol v hv).inv (hn v hv)).differentiableAt.differentiableWithinAt
  have hF : MapsTo F U U := by
    intro v hv
    change 0 < ((W v)⁻¹).im
    rw [inv_im]
    exact div_pos (neg_pos.mpr (hl hv)) (normSq_pos.mpr (hn v hv))
  obtain ⟨u, hd', hu⟩ := inverse_hol hd hF (h.loss hm)
  refine ⟨W ∘ u, fun z hz => (h.hol _ (hu z hz).1).comp (hd' z hz), ?_, ?_⟩
  · intro z hz
    have hz' : -conj z ∈ U := by simpa [upperHalfPlaneSet] using hz
    obtain ⟨hi, he⟩ := hu z hz
    have hi' : -conj (u z) ∈ U := by simpa [upperHalfPlaneSet] using hi
    have he' : -conj (u z) - F (-conj (u z)) = -conj z := by
      conv_rhs => rw [← he, map_sub]
      unfold F
      rw [h.symm _ hi, inv_neg, map_inv₀]
      ring
    simp only [Function.comp_apply, shift_unique hd hF hz' (hu _ hz').1 hi' (hu _ hz').2 he',
      h.symm _ hi]
  · intro z hz
    obtain ⟨hi, he⟩ := hu z hz
    change z + F (u z) ∈ U ∧ W (z + F (u z)) = W (u z)
    rw [eq_sub_iff_add_eq.mp he.symm]
    exact ⟨hi, rfl⟩

/-- If `N` is the shift of an admissible `W` of positive mass, then for each `p > 0`
the height `r = -Im(N(ip))` is positive and equals the height of `W` at slope `p + 1/r`. -/
public lemma Transforms.axis (t : Transforms W N) (h : Admissible A m W) (hm : 0 < m)
    {p : ℝ} (hp : 0 < p) : 0 < height N p ∧
    height W (p + (height N p)⁻¹) = height N p := by
  have hu : I * p ∈ U := by simpa [upperHalfPlaneSet] using hp
  obtain ⟨hw, he⟩ := t.rel _ hu
  have hlow := h.low hm hw
  rw [he] at hlow
  refine ⟨neg_pos.mpr hlow, ?_⟩
  have hre : (N (I * p)).re = -(N (I * p)).re := by
    simpa using congrArg re (t.symm _ hu)
  have e : N (I * p) = -(I * ↑(height N p)) := by
    apply Complex.ext <;> simp [height]
    linarith
  have hi : I * ↑(p + (height N p)⁻¹) = I * p + (N (I * p))⁻¹ := by
    rw [e, inv_neg, mul_inv, inv_I, neg_mul, neg_neg, ofReal_add, ofReal_inv, mul_add]
  change -(W _).im = _
  rw [hi, he]
  rfl

/-- The shift reduces the axis mass of a positive-mass admissible input by one. -/
public lemma Transforms.mass (t : Transforms W N) (h : Admissible A m W) (hm : 0 < m) :
    Tendsto (fun p => p * height N p) atTop (𝓝 (m - 1)) := by
  let q (p : ℝ) := p + (height N p)⁻¹
  have hq : Tendsto q atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact le_add_of_nonneg_right (inv_pos.mpr (t.axis h hm hp).1).le
  refine ((h.mass.comp hq).sub_const 1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  obtain ⟨ha, he⟩ := t.axis h hm hp
  change q p * height W (q p) - 1 = p * height N p
  unfold q
  rw [he, add_mul, inv_mul_cancel₀ ha.ne', add_sub_cancel_right]

end

end MathlibExt.Geometry.Equichordal
