/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UnitInterval

/-!
# The integrated radial equation

Let `A` be a one-form with values in the bounded endomorphisms of a real
Banach space, smooth on a ball of positive radius about zero. The integral
operator with coefficient `t ↦ A (t • v) v` on the unit interval vanishes at
`v = 0`. For endpoints `v` near zero, the integrated system is invertible and
the solution with fixed initial value depends differentiably on `v` in the
uniform norm.
-/

set_option backward.isDefEq.respectTransparency false
public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalRadial

open Set Filter Topology Metric
open scoped unitInterval ContDiff

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise application of a continuous path of bounded real-linear maps to
a continuous path of vectors on the unit interval, as a bounded bilinear map. -/
@[expose] def act : C(I, E →L[ℝ] F) →L[ℝ] C(I, E) →L[ℝ] C(I, F) := by
  let m : C(I, E →L[ℝ] F) →ₗ[ℝ] C(I, E) →ₗ[ℝ] C(I, F) :=
    LinearMap.mk₂ ℝ (fun a p => ⟨fun t => a t (p t), a.continuous.clm_apply p.continuous⟩)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun a p q => ContinuousMap.ext fun t => map_add (a t) (p t) (q t))
      (fun c a p => ContinuousMap.ext fun t => map_smul (a t) c (p t))
  refine LinearMap.mkContinuous₂ (E := C(I, E →L[ℝ] F)) (F := C(I, E))
    (G := C(I, F)) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) m 1 fun a p => ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  exact ((a t).le_opNorm (p t)).trans (mul_le_mul (a.norm_coe_le_norm t)
    (p.norm_coe_le_norm t) (norm_nonneg (p t)) (norm_nonneg a))

/-- Integration from zero to a variable endpoint on the unit interval in a
real Banach space, using the constant extension at each end. -/
private def primitive [CompleteSpace E] : C(I, E) →L[ℝ] C(I, E) := by
  let f (p : C(I, E)) := IccExtend (zero_le_one : (0 : ℝ) ≤ 1) p
  have hc (p : C(I, E)) : Continuous (f p) := p.continuous.Icc_extend'
  let J : C(I, E) →ₗ[ℝ] C(I, E) :=
    { toFun := fun p => ⟨fun t => ∫ s in (0 : ℝ)..t.val, f p s,
        (intervalIntegral.differentiable_integral_of_continuous (a := 0)
          (hc p)).continuous.comp continuous_subtype_val⟩
      map_add' := fun p q => ContinuousMap.ext fun t =>
        intervalIntegral.integral_add ((hc p).intervalIntegrable _ _)
          ((hc q).intervalIntegrable _ _)
      map_smul' := fun c p => ContinuousMap.ext fun t =>
        intervalIntegral.integral_smul c (f p) }
  refine J.mkContinuous 1 fun p => ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := f p) (a := 0) (b := t)
    (C := ‖p‖) (fun s _ => p.norm_coe_le_norm _)).trans ?_
  rw [sub_zero, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.property.2

private theorem path_deriv {f : V → C(I, E)} {D : V → C(I, V →L[ℝ] E)} {v : V}
    (hd : ∀ᶠ y in 𝓝 v, ∀ t : I, HasFDerivAt (fun z => f z t) (D y t) y)
    (hc : ContinuousAt D v) :
    HasFDerivAt f ((act (D v)).comp (ContinuousLinearMap.const ℝ I)) v := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (hd.and (hc.eventually
    (Metric.ball_mem_nhds (D v) hε)))
  filter_upwards [Metric.ball_mem_nhds v hδ] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro t
  refine (convex_ball v δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun z => f z t) (f' := fun z => D z t) (φ := D v t)
    (fun z hz => ((h hz).1 t).hasFDerivWithinAt) (fun z hz => ?_) (mem_ball_self hδ) hy
  exact ((D z - D v).norm_coe_le_norm t).trans
    (by rw [← dist_eq_norm]; exact le_of_lt (h hz).2)

/-- Scaling by a parameter on the unit interval preserves any open ball about zero
by `Convex.smul_mem_of_zero_mem`. -/
theorem radial_mem {v : V} {r : ℝ} (hv : v ∈ ball (0 : V) r) (t : I) :
    (t : ℝ) • v ∈ ball (0 : V) r := by
  exact (convex_ball _ _).smul_mem_of_zero_mem
    (mem_ball_self (lt_of_le_of_lt dist_nonneg (mem_ball.mp hv))) hv t.property

variable (A : V → V →L[ℝ] E →L[ℝ] E)

/-- The coefficient on a radial segment, set to zero if it is discontinuous. -/
def coeff (v : V) : C(I, E →L[ℝ] E) :=
  ContinuousMap.mkD (fun t : I => A ((t : ℝ) • v) v) 0

private def variationCoeff (v : V) (t : I) : V →L[ℝ] E →L[ℝ] E :=
  A ((t : ℝ) • v) + (t : ℝ) • (fderiv ℝ A ((t : ℝ) • v)).flip v

variable {A} {r : ℝ} (hA : ∀ z ∈ ball (0 : V) r, ContDiffAt ℝ ∞ A z)
  {v : V} (hv : v ∈ ball (0 : V) r)

include hA hv in
/-- For a smooth operator-valued one-form on a ball about zero and an endpoint
in the ball, the coefficient evaluates the form along the segment on its velocity. -/
theorem coeff_apply (t : I) : coeff A v t = A ((t : ℝ) • v) v := by
  apply ContinuousMap.mkD_apply_of_continuous
  apply continuous_iff_continuousAt.mpr
  intro s
  exact ((hA _ (radial_mem hv s)).continuousAt.comp (f := fun z : I => z.val • v)
    (continuous_subtype_val.smul continuous_const).continuousAt).clm_apply continuousAt_const

include hA hv in
private theorem coeff_deriv :
    ∃ D : V →L[ℝ] C(I, E →L[ℝ] E), HasFDerivAt (coeff A) D v ∧
      ∀ w t, D w t = variationCoeff A v t w := by
  let D (y : V) := ContinuousMap.mkD (variationCoeff A y) 0
  have hc : Continuous (fun p : ball (0 : V) r × I => variationCoeff A p.1.val p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let g (q : ball (0 : V) r × I) := q.2.val • q.1.val
    have hs : ContinuousAt g p := by unfold g; fun_prop
    have ha := hA _ (radial_mem p.1.property p.2)
    exact (ha.continuousAt.comp (f := g) hs).add
      ((continuous_subtype_val.comp continuous_snd).continuousAt.smul
      (((ContinuousLinearMap.flipₗᵢ ℝ V V (E →L[ℝ] E)).continuous.continuousAt.comp
        ((ha.continuousAt_fderiv (by simp)).comp (f := g) hs)).clm_apply
          (continuous_subtype_val.comp continuous_fst).continuousAt))
  have he (y : V) (hy : y ∈ ball (0 : V) r) (t : I) : D y t = variationCoeff A y t :=
    ContinuousMap.mkD_apply_of_continuous
      (hc.comp (continuous_const (y := (⟨y, hy⟩ : ball (0 : V) r)) |>.prodMk continuous_id))
  refine ⟨_, path_deriv (D := D) ?_ ?_, fun w t => congrArg (fun L : V →L[ℝ] E →L[ℝ] E =>
    L w) (he v hv t)⟩
  · filter_upwards [isOpen_ball.mem_nhds hv] with y hy t
    rw [he y hy t]
    have ha := ((hA _ (radial_mem hy t)).differentiableAt (by simp)).hasFDerivAt
    have hd := (ha.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t.val)).clm_apply
      (hasFDerivAt_id (𝕜 := ℝ) y)
    apply HasFDerivAt.congr_of_eventuallyEq _ (show (fun z => coeff A z t) =ᶠ[𝓝 y]
        fun z => A (t.val • z) z from by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using coeff_apply hA hz t)
    convert! hd using 1
    ext w
    simp [variationCoeff]
  · refine ContinuousOn.continuousAt (s := ball (0 : V) r) ?_ (isOpen_ball.mem_nhds hv)
    rw [continuousOn_iff_continuous_domRestrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hc.congr fun p => (he _ p.1.property p.2).symm

variable [CompleteSpace E]

local notation "extend" => IccExtend (zero_le_one : (0 : ℝ) ≤ 1)

private theorem integral_iff (p f : C(I, E)) (u : E) :
    p + primitive f = ContinuousMap.const I u ↔
    p 0 = u ∧ ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend p) (-extend f t) t := by
  have hc : Continuous (extend f) := f.continuous.Icc_extend'
  constructor
  · intro h
    have he (s : I) : p s + (∫ x in (0 : ℝ)..s.val, extend f x) = u :=
      DFunLike.congr_fun h s
    refine ⟨by simpa using he 0, fun t ht => ?_⟩
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    apply (hd.const_sub u).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hs' : s ∈ I := ⟨hs.1.le, hs.2.le⟩
    exact (IccExtend_val zero_le_one p ⟨s, hs'⟩).trans (eq_sub_of_add_eq (he ⟨s, hs'⟩))
  · rintro ⟨h0, h⟩
    apply ContinuousMap.ext
    intro t
    have hp : Continuous (extend p) := p.continuous.Icc_extend'
    have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (f := fun s => -extend p s) (f' := extend f) (a := 0) (b := t.val)
      hp.neg.continuousOn (fun s hs => by
        rw [min_eq_left t.property.1, max_eq_right t.property.1] at hs
        have hd := (h s ⟨hs.1, hs.2.trans_le t.property.2⟩).neg
        rw [neg_neg] at hd
        exact hd.hasDerivWithinAt) (hc.intervalIntegrable _ _)
    change p t + (∫ x in (0 : ℝ)..t.val, extend f x) = u
    rw [hi, IccExtend_val, show extend p 0 = u from (IccExtend_val zero_le_one p 0).trans h0]
    abel

/-- Identity plus the Volterra operator with radial coefficient on continuous
paths in the real Banach space. The coefficient defaults to zero
if the radial coefficient is discontinuous in time. -/
def system (A : V → V →L[ℝ] E →L[ℝ] E) (v : V) : C(I, E) →L[ℝ] C(I, E) :=
  ContinuousLinearMap.id ℝ _ + primitive.comp (act (coeff A v))

/-- A continuous path in a real Banach space solves the integrated equation with
constant data exactly when it has the given initial value and solves the radial
ODE on the open unit interval, with the same coefficient convention as `system`. -/
theorem system_iff (p : C(I, E)) (u : E) :
    system A v p = ContinuousMap.const I u ↔
    p 0 = u ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (extend p) (-extend (act (coeff A v) p) t) t :=
  integral_iff _ _ _

/-- The integrated system at the center is the identity for every operator-valued
form on the parameter space and every real Banach target. -/
theorem system_zero (A : V → V →L[ℝ] E →L[ℝ] E) :
    system A 0 = ContinuousLinearMap.id ℝ _ := by
  have h0 : coeff A 0 = 0 := by
    simp only [coeff, map_zero]
    rw [ContinuousMap.mkD_of_continuous continuous_const]
    rfl
  rw [system, h0, map_zero, ContinuousLinearMap.comp_zero, add_zero]

include hA hv in
private theorem system_diff : DifferentiableAt ℝ (system A) v := by
  obtain ⟨D, hd, _⟩ := coeff_deriv hA hv
  unfold system
  have h : DifferentiableAt ℝ (fun y => act (coeff A y)) v :=
    (act (E := E) (F := E)).differentiableAt.comp v hd.differentiableAt
  exact (differentiableAt_const (ContinuousLinearMap.id ℝ C(I, E))).add
    ((differentiableAt_const (primitive (E := E))).clm_comp h)

include hA in
/-- If a one-form with values in the bounded endomorphisms of a real Banach
space is smooth on a ball of positive radius about zero, the integrated
system is invertible for every endpoint sufficiently near zero. -/
theorem system_invertible (hr : 0 < r) :
    ∀ᶠ v in 𝓝 (0 : V), (system A v).IsInvertible := by
  have hi : (system A 0).IsInvertible := by
    rw [system_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  exact (system_diff hA (mem_ball_self hr)).continuousAt.eventually hi.eventually_nhds

/-- For a one-form with values in the bounded endomorphisms of a real Banach
space, apply the inverse integrated system at endpoint `v` to the constant
path with value `u`. The result is the zero path if the system is not invertible. -/
@[expose] def solution (A : V → V →L[ℝ] E →L[ℝ] E) (u : E) (v : V) : C(I, E) :=
  (system A v).inverse (.const I u)

include hA in
/-- Let `A` be a one-form with values in the bounded endomorphisms of a real
Banach space, smooth on a ball of positive radius about zero. For every initial
vector `u` and all endpoints `v` sufficiently near zero, the path `p = solution A u v`
solves the integrated equation and depends Fréchet differentiably on `v` in
the uniform norm. For each direction `w` there is a continuous operator path
`b` on the closed unit interval with
`b t = A (t • v) w + t • fderiv ℝ A (t • v) w v`.
The endpoint derivative `q` in direction `w` starts at zero and satisfies
`q′(t) = -(A (t • v) v (q t) + b t (p t))` on the open unit interval. -/
theorem solution_variation (hr : 0 < r) (u : E) :
    ∀ᶠ v in 𝓝 (0 : V),
      system A v (solution A u v) = .const I u ∧
      DifferentiableAt ℝ (solution A u) v ∧
      ∀ w : V, ∃ b : C(I, E →L[ℝ] E),
        (∀ t : I, b t = A (t.val • v) w + t.val • fderiv ℝ A (t.val • v) w v) ∧
        let q := fderiv ℝ (solution A u) v w
        q 0 = 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend q)
          (-extend (act (coeff A v) q + act b (solution A u v)) t) t := by
  have hi := system_invertible hA hr
  have he : ∀ᶠ v in 𝓝 (0 : V), system A v (solution A u v) = .const I u :=
    hi.mono fun _ h => h.self_apply_inverse _
  filter_upwards [hi, eventually_eventually_nhds.mpr he, ball_mem_nhds (0 : V) hr]
    with v h h' hv
  have dp : DifferentiableAt ℝ (solution A u) v :=
    (((h.contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp v
      (system_diff hA hv)).clm_apply (differentiableAt_const _)
  refine ⟨h'.self_of_nhds, dp, fun w => ?_⟩
  obtain ⟨D, hd, hD⟩ := coeff_deriv hA hv
  refine ⟨D w, hD w, ?_⟩
  have d := dp.hasFDerivAt
  have da := ((act (E := E) (F := E)).hasFDerivAt.comp (f := coeff A) v hd).clm_apply d
  have dt := d.add ((primitive (E := E)).hasFDerivAt.comp
    (f := fun y => act (coeff A y) (solution A u y)) v da)
  have hz := dt.unique
    ((hasFDerivAt_const (𝕜 := ℝ) (ContinuousMap.const I u) v).congr_of_eventuallyEq h')
  have hw := DFunLike.congr_fun hz w
  change fderiv ℝ (solution A u) v w +
    primitive (act (coeff A v) (fderiv ℝ (solution A u) v w) + act (D w) (solution A u v)) = 0 at hw
  exact (integral_iff _ _ 0).mp hw

end MathlibExt.AlgebraicGeometry.HorizontalRadial
