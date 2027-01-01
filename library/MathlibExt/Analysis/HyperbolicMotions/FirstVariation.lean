/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.HyperbolicMotions.AveragedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# First variation on a collision-free interval

For a finite family of continuous linear separation maps on a finite-dimensional real
inner product space, suppose an optimal path stays in an open set at positive times
and the potential there has a nonnegative real `C¹` representative. For `0 < a < c < b`,
differentiating along tent perturbations gives the difference of the chord velocities
on `[a,c]` and `[c,b]` in terms of the gradient.
-/

noncomputable section

open MeasureTheory Real Set Filter Gradient
open scoped ENNReal RealInnerProductSpace Topology

namespace HyperbolicMotions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a c b : ℝ} {Ω : Set F} {V : F → ℝ}

omit [InnerProductSpace ℝ F] in
private lemma tube {Y : ℝ → ℝ → F} (hY : Continuous (Function.uncurry Y))
    (ho : IsOpen Ω) (h : ∀ t ∈ Icc a b, Y 0 t ∈ Ω) :
    ∃ S ∈ 𝓝 (0 : ℝ), IsCompact S ∧ ∀ s ∈ S, ∀ t ∈ Icc a b, Y s t ∈ Ω := by
  have hm : ({0} : Set ℝ) ×ˢ Icc a b ⊆ (Function.uncurry Y) ⁻¹' Ω := by
    rintro ⟨s,t⟩ ⟨hs, ht⟩
    change s = 0 at hs
    subst s
    exact h t ht
  obtain ⟨U, W, hU, -, h0, hw, he⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (ho.preimage hY) hm
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (h0 rfl))
  exact ⟨_, Metric.closedBall_mem_nhds _ hr, isCompact_closedBall _ _,
    fun _ hs _ ht ↦ he (show (_, _) ∈ U ×ˢ W from ⟨hsub hs, hw ht⟩)⟩

private lemma vary_integral {Y : ℝ → ℝ → F} (hY : Continuous (Function.uncurry Y))
    {Z : ℝ → F} (hZ : Continuous Z) (hd : ∀ s t, HasDerivAt (fun z ↦ Y z t) (Z t) s)
    (ho : IsOpen Ω) (hV : ContDiffOn ℝ 1 V Ω) (hab : a ≤ b)
    {S : Set ℝ} (hS : S ∈ 𝓝 (0 : ℝ)) (hk : IsCompact S)
    (h : ∀ s ∈ S, ∀ t ∈ Icc a b, Y s t ∈ Ω) :
    HasDerivAt (fun s ↦ ∫ t in a..b, V (Y s t))
      (∫ t in a..b, fderiv ℝ V (Y 0 t) (Z t)) 0 := by
  let D (s t : ℝ) := fderiv ℝ V (Y s t) (Z t)
  have hc : ContinuousOn (Function.uncurry D) (S ×ˢ Icc a b) :=
    ((hV.continuousOn_fderiv_of_isOpen ho le_rfl).comp (s := S ×ˢ Icc a b) hY.continuousOn
      (fun p hp ↦ h p.1 hp.1 p.2 hp.2)).clm_apply (hZ.comp continuous_snd).continuousOn
  obtain ⟨M, hM⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have h0 := mem_of_mem_nhds hS
  have hU (s : ℝ) (hs : s ∈ S) : ContinuousOn (fun t ↦ V (Y s t)) (Icc a b) :=
    hV.continuousOn.comp (hY.comp (continuous_const.prodMk continuous_id)).continuousOn (h s hs)
  have hD : ContinuousOn (D 0) (Icc a b) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨h0, ht⟩)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun s t ↦ V (Y s t)) (F' := D) (bound := fun _ ↦ M)
    hS ?_ ((hU 0 h0).intervalIntegrable_of_Icc hab) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hS] with s hs
    rw [uIoc_of_le hab]
    exact ((hU s hs).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hab]
    exact (hD.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hab]
    exact .of_forall fun t ht s hs ↦ hM (s, t) ⟨hs, Ioc_subset_Icc_self ht⟩
  · rw [uIoc_of_le hab]
    refine .of_forall fun t ht s hs ↦ ?_
    have hmem := h s hs t (Ioc_subset_Icc_self ht)
    exact ((ho.contDiffOn_iff.mp hV hmem).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      s (hd s t)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : ι → F →L[ℝ] E} {x v : F} {u : Control F} {R : ℝ}

private lemma real_action {y : ℝ → F} (hy : Continuous y) (hab : a ≤ b) (w : Control F)
    (hV : ContDiffOn ℝ 1 V Ω) (h : ∀ t ∈ Icc a b, y t ∈ Ω)
    (hp : ∀ z ∈ Ω, 0 ≤ V z ∧ ENNReal.ofReal (V z) = potential L z) :
    0 ≤ ‖w‖ ^ 2 / 2 + (∫ t in a..b, V (y t)) ∧
    ENNReal.ofReal (‖w‖ ^ 2 / 2 + ∫ t in a..b, V (y t)) =
      kinetic w + (∫⁻ t in Ioc a b, potential L (y t)) := by
  have hi : IntegrableOn (fun t ↦ V (y t)) (Ioc a b) :=
    ((hV.continuousOn.comp hy.continuousOn h).intervalIntegrable_of_Icc hab).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun t ↦ V (y t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hp _ (h t (Ioc_subset_Icc_self ht))).1
  rw [intervalIntegral.integral_of_le hab]
  have hnn := integral_nonneg_of_ae hn
  refine ⟨add_nonneg (by positivity) hnn, ?_⟩
  rw [ENNReal.ofReal_add (by positivity) hnn, ofReal_integral_eq_lintegral_ofReal hi hn, kinetic]
  congr 1
  exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (hp _ (h t (Ioc_subset_Icc_self ht))).2

variable [FiniteDimensional ℝ F]

/-- If `V` is a real-valued `C¹` function on an open subset `Ω` of a finite-dimensional real
inner product space, then its gradient is continuous on `Ω`. -/
public lemma gradient_continuous (hV : ContDiffOn ℝ 1 V Ω) (ho : IsOpen Ω) :
    ContinuousOn (∇ V) Ω :=
  (InnerProductSpace.toDual ℝ F).symm.continuous.comp_continuousOn
    (hV.continuousOn_fderiv_of_isOpen ho le_rfl)

/-- Let `L` be a finite family of continuous linear maps from a finite-dimensional real inner
product space to a real inner product space. Suppose `Optimal L x v u R` holds, the path lies in
an open set `Ω` at every positive time, and `V` is a nonnegative real `C¹` representative of
`potential L` there. For `0 < a < c < b` the chord velocity on `[a,c]` minus that on `[c,b]` is
minus the integral of the gradient along the path weighted by the unit-height tent. -/
public theorem Optimal.tent_identity (h : Optimal L x v u R) (ho : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) (hp : ∀ z ∈ Ω, 0 ≤ V z ∧ ENNReal.ofReal (V z) = potential L z)
    (hy : ∀ t > 0, path x v u t ∈ Ω) (ha : 0 < a) (hac : a < c) (hcb : c < b) :
    (c - a)⁻¹ • (path x v u c - path x v u a) -
      (b - c)⁻¹ • (path x v u b - path x v u c) +
      (∫ t in a..b, tent a c b t • ∇ V (path x v u t)) = 0 := by
  have hab := (hac.trans hcb).le
  apply ext_inner_left ℝ
  intro e
  let D := bump a c b e
  let Y (s t : ℝ) := path x v u t + (s * tent a c b t) • e
  have hY : Continuous (Function.uncurry Y) := by unfold Y Function.uncurry; fun_prop
  have h0 (t : ℝ) : Y 0 t = path x v u t := by simp [Y]
  obtain ⟨S, hS, hk, hs⟩ := tube hY ho (a := a) (b := b) fun t ht ↦ by
    rw [h0]; exact hy t (ha.trans_le ht.1)
  let A (s : ℝ) := ‖u + s • D‖ ^ 2 / 2 + ∫ t in a..b, V (Y s t)
  have hm : IsLocalMin A 0 := by
    have hc : Continuous (fun s : ℝ ↦ ‖u + s • D‖) := by fun_prop
    have hr := hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds
      (show ‖u + (0 : ℝ) • D‖ < R by simpa using h.interior))
    have eq (s : ℝ) (hs' : s ∈ S) := real_action
      (y := Y s) (by unfold Y; fun_prop) hab (u + s • D) hV (hs s hs') hp
    filter_upwards [hS, hr] with s hmem hnorm
    change A 0 ≤ A s
    rw [← ENNReal.ofReal_le_ofReal_iff (eq s hmem).1]
    unfold A
    rw [(eq 0 (mem_of_mem_nhds hS)).2, (eq s hmem).2, zero_smul, add_zero]
    simp_rw [h0]
    exact h.tent_compare ha hac hcb e s (le_of_lt hnorm)
  have hd (s t : ℝ) : HasDerivAt (fun z ↦ Y z t) (tent a c b t • e) s := by
    simpa only [Y, one_mul] using (((hasDerivAt_id' s).mul_const (tent a c b t)).smul_const e
      |>.const_add (path x v u t))
  have hpot := vary_integral hY (Z := fun t ↦ tent a c b t • e) (by fun_prop)
    hd ho hV hab hS hk hs
  have hkin : HasDerivAt (fun s : ℝ ↦ ‖u + s • D‖ ^ 2 / 2) ⟪D, u⟫ 0 := by
    have hd' := (((hasDerivAt_id' (0 : ℝ)).smul_const D).const_add u).norm_sq.div_const 2
    simpa [real_inner_comm D] using hd'
  have hv := hm.hasDerivAt_eq_zero (hkin.add hpot)
  have hint : IntervalIntegrable (fun t ↦ tent a c b t • ∇ V (path x v u t)) volume a b :=
    ((continuous_tent a c b).continuousOn.smul ((gradient_continuous hV ho).comp
      (s := Icc a b) (continuous_path x v u).continuousOn fun t ht ↦
        hy t (ha.trans_le ht.1))).intervalIntegrable_of_Icc hab
  rw [inner_add_right, inner_zero_right, ← bump_inner hac hcb x v e u]
  have eq : ⟪e, ∫ t in a..b, tent a c b t • ∇ V (path x v u t)⟫ =
      ∫ t in a..b, fderiv ℝ V (Y 0 t) (tent a c b t • e) := by
    refine ((innerSL ℝ e).intervalIntegral_comp_comm hint).symm.trans ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change ⟪e, tent a c b t • ∇ V (path x v u t)⟫ = _
    rw [h0, real_inner_smul_right, real_inner_comm, inner_gradient_left, map_smul, smul_eq_mul]
  rw [eq]
  exact hv

end HyperbolicMotions
