/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeChernWeilClassIndependence
import Mathlib.Tactic.NoncommRing

/-!
# Curvature in a local frame

An affine change of frame makes a connection matrix vanish at a point.
There the cyclic sum of first derivatives of its curvature vanishes by
symmetry of the second derivative of the connection matrix.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas

open SmoothHarmonicBundleGeometry Filter
open scoped ContDiff Matrix.Norms.Elementwise Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} {x : E}

/-- The matrix product rule `hasFDerivAt_mul` evaluated on a vector. -/
private theorem deriv_mul {f g : E → Matrices r}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : E) :
    fderiv ℝ (fun y => f y * g y) x u =
      f x * fderiv ℝ g x u + fderiv ℝ f x u * g x :=
  DFunLike.congr_fun (hasFDerivAt_mul hf.hasFDerivAt hg.hasFDerivAt).fderiv u

variable {A B : E → E →L[ℝ] Matrices r} {Q : E → Matrices r}

/-- Curvature of a complex matrix of real one-forms on a real normed space,
with the product in the order prescribed by the connection. -/
@[expose] public def localCurvature (A : E → E →L[ℝ] Matrices r) (x u v : E) : Matrices r :=
  fderiv ℝ A x u v - fderiv ℝ A x v u + A x u * A x v - A x v * A x u

/-- For a smooth complex connection matrix at a point of a real normed space,
its curvature evaluated on any two fixed vectors is smooth there. -/
public theorem localCurvature_contDiffAt (hA : ContDiffAt ℝ ∞ A x) (u v : E) :
    ContDiffAt ℝ ∞ (fun y => localCurvature A y u v) x := by
  have h := hA.fderiv_right (m := ∞) (by simp)
  have hd (a b : E) := (h.clm_apply (contDiffAt_const (c := a))).clm_apply
    (contDiffAt_const (c := b))
  have hp (a b : E) := contDiffAt_mul (hA.clm_apply (contDiffAt_const (c := a)))
    (hA.clm_apply (contDiffAt_const (c := b)))
  exact (((hd u v).sub (hd v u)).add (hp u v)).sub (hp v u)

/-- The constant-vector case of `fderiv_clm_apply`. -/
private theorem deriv_eval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → E →L[ℝ] F} (hf : DifferentiableAt ℝ f x) (u v : E) :
    fderiv ℝ (fun y => f y v) x u = fderiv ℝ f x u v := by
  rw [fderiv_clm_apply hf (differentiableAt_const v)]
  simp

private theorem deriv_gauge (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x)
    (hQ : ContDiffAt ℝ ∞ Q x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, Q y * B y v = A y v * Q y + fderiv ℝ Q y v) (u v : E) :
    Q x * fderiv ℝ B x u v + fderiv ℝ Q x u * B x v =
      A x v * fderiv ℝ Q x u + fderiv ℝ A x u v * Q x + fderiv ℝ (fderiv ℝ Q) x u v := by
  have he : (fun y => Q y * B y v) =ᶠ[𝓝 x] fun y => A y v * Q y + fderiv ℝ Q y v :=
    h.mono fun _ hy => hy v
  have hq := hQ.differentiableAt (by simp)
  have ha := hA.clm_apply (contDiffAt_const (c := v))
  have hb := hB.clm_apply (contDiffAt_const (c := v))
  have hd := hQ.fderiv_right (m := ∞) (by simp)
  have e := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) u
  rw [fderiv_fun_add ((contDiffAt_mul ha hQ).differentiableAt (by simp))
    ((hd.clm_apply contDiffAt_const).differentiableAt (by simp)), add_apply,
    deriv_mul hq (hb.differentiableAt (by simp)), deriv_mul (ha.differentiableAt (by simp)) hq,
    deriv_eval (hA.differentiableAt (by simp)), deriv_eval (hB.differentiableAt (by simp)),
    deriv_eval (hd.differentiableAt (by simp))] at e
  exact e

/-- Two complex connection matrices and a matrix field smooth at a point of
a real normed space satisfy the curvature intertwining law there if they
satisfy the connection intertwining law in a neighborhood. -/
public theorem localCurvature_intertwine (hA : ContDiffAt ℝ ∞ A x)
    (hB : ContDiffAt ℝ ∞ B x) (hQ : ContDiffAt ℝ ∞ Q x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, Q y * B y v = A y v * Q y + fderiv ℝ Q y v) (u v : E) :
    Q x * localCurvature B x u v = localCurvature A x u v * Q x := by
  have e (a b : E) :
      Q x * fderiv ℝ B x a b =
        A x b * fderiv ℝ Q x a + fderiv ℝ A x a b * Q x +
          fderiv ℝ (fderiv ℝ Q) x a b - fderiv ℝ Q x a * B x b :=
    eq_sub_of_add_eq (deriv_gauge hA hB hQ h a b)
  have d (a : E) : fderiv ℝ Q x a = Q x * B x a - A x a * Q x :=
    eq_sub_of_add_eq' (h.self_of_nhds a).symm
  simp only [localCurvature, mul_sub, mul_add, e,
    (hQ.isSymmSndFDerivAt (by simp)).eq u v, d]
  noncomm_ring

private theorem deriv_normal (hA : ContDiffAt ℝ ∞ A x) (h0 : A x = 0) (u v w : E) :
    fderiv ℝ (fun y => localCurvature A y v w) x u =
      fderiv ℝ (fderiv ℝ A) x u v w - fderiv ℝ (fderiv ℝ A) x u w v := by
  have h := hA.fderiv_right (m := ∞) (by simp)
  have hd (a b : E) := (h.clm_apply (contDiffAt_const (c := a))).clm_apply
    (contDiffAt_const (c := b))
  have ha (a : E) := hA.clm_apply (contDiffAt_const (c := a))
  have hp (a b : E) := contDiffAt_mul (ha a) (ha b)
  have he (a b : E) :
      fderiv ℝ (fun y => fderiv ℝ A y a b) x u = fderiv ℝ (fderiv ℝ A) x u a b := by
    rw [deriv_eval ((h.clm_apply contDiffAt_const).differentiableAt (by simp)),
      deriv_eval (h.differentiableAt (by simp))]
  unfold localCurvature
  rw [fderiv_fun_sub ((((hd v w).sub (hd w v)).add (hp v w)).differentiableAt (by simp))
      ((hp w v).differentiableAt (by simp)),
    fderiv_fun_add (((hd v w).sub (hd w v)).differentiableAt (by simp))
      ((hp v w).differentiableAt (by simp)),
    fderiv_fun_sub ((hd v w).differentiableAt (by simp)) ((hd w v).differentiableAt (by simp))]
  simp only [sub_apply, add_apply, he,
    deriv_mul ((ha v).differentiableAt (by simp)) ((ha w).differentiableAt (by simp)),
    deriv_mul ((ha w).differentiableAt (by simp)) ((ha v).differentiableAt (by simp)),
    h0, zero_apply, zero_mul, mul_zero, add_zero, sub_zero]

/-- At a zero of a smooth complex connection matrix on a real normed space,
the cyclic sum of the three directional derivatives of its curvature vanishes. -/
public theorem localCurvature_cyclic (hA : ContDiffAt ℝ ∞ A x) (h0 : A x = 0) (u v w : E) :
    fderiv ℝ (fun y => localCurvature A y v w) x u +
    fderiv ℝ (fun y => localCurvature A y w u) x v +
    fderiv ℝ (fun y => localCurvature A y u v) x w = 0 := by
  have hs := hA.isSymmSndFDerivAt (by simp)
  rw [deriv_normal hA h0, deriv_normal hA h0, deriv_normal hA h0, hs.eq u v, hs.eq u w, hs.eq v w]
  abel

private theorem smooth_det (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (Q y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun _ _ => contDiffAt_const.mul (contDiffAt_prod fun _ _ => h _ _)

private theorem smooth_inverse (hQ : ContDiffAt ℝ ∞ Q x) (h : (Q x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (Q y)⁻¹) x := by
  let e : (Fin r → Fin r → ℂ) ≃L[ℝ] Matrices r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have he : ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x := fun i j =>
    contDiffAt_pi.mp (contDiffAt_pi.mp (e.symm.contDiff.contDiffAt.comp x hQ) i) j
  apply (e.symm.comp_contDiffAt_iff).mp
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  change ContDiffAt ℝ ∞ (fun y => (Q y)⁻¹ i j) x
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((smooth_det he).inv h).mul
  apply smooth_det
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne ha]
    exact he a b

/-- A complex connection matrix smooth throughout a neighborhood of a point
of a real normed space has a smooth local change of frame making it zero
there. On a neighborhood the transformed curvature is conjugate by the
same invertible matrix. -/
public theorem exists_normal_connection (hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y) :
    ∃ (B : E → E →L[ℝ] Matrices r) (Q : E → Matrices r), B x = 0 ∧ Q x = 1 ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ B y ∧ ContDiffAt ℝ ∞ Q y ∧ IsUnit (Q y).det ∧
        (∀ v, Q y * B y v = A y v * Q y + fderiv ℝ Q y v) ∧
        ∀ u v, Q y * localCurvature B y u v = localCurvature A y u v * Q y := by
  let Q : E → Matrices r := fun y => 1 - A x (y - x)
  have hx : Q x = 1 := by simp [Q]
  have hQ : ContDiff ℝ ∞ Q :=
    contDiff_const.sub ((A x).contDiff.comp (contDiff_id.sub contDiff_const))
  have hd (y : E) : fderiv ℝ Q y = -A x := by
    have H := (A x).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)
    simpa [Q] using (H.const_sub (1 : Matrices r)).fderiv
  have hu : ∀ᶠ y in 𝓝 x, IsUnit (Q y).det := by
    have hc : ContinuousAt (fun y => (Q y).det) x := hQ.continuous.matrix_det.continuousAt
    refine (hc.eventually_ne (by simp [hx] : (Q x).det ≠ 0)).mono ?_
    exact fun _ hy => isUnit_iff_ne_zero.mpr hy
  let m := mulBilin r
  let B : E → E →L[ℝ] Matrices r :=
    fun y => (m (Q y)⁻¹).comp ((m.flip (Q y)).comp (A y) - A x)
  have hb (y v : E) : B y v = (Q y)⁻¹ * (A y v * Q y - A x v) := rfl
  have h : ∀ᶠ y in 𝓝 x, ∀ v, Q y * B y v = A y v * Q y + fderiv ℝ Q y v := by
    filter_upwards [hu] with y hy v
    rw [hb, ← mul_assoc, Matrix.mul_nonsing_inv _ hy, one_mul, hd, neg_apply, sub_eq_add_neg]
  refine ⟨B, Q, ?_, hx, ?_⟩
  · ext v : 1
    simp [hb, hx]
  filter_upwards [hu, hA, eventually_eventually_nhds.mpr h] with y hy ha he
  have hi := smooth_inverse hQ.contDiffAt (isUnit_iff_ne_zero.mp hy)
  have hs : ContDiffAt ℝ ∞ B y :=
    (m.contDiff.contDiffAt.comp y hi).clm_comp
      (((m.flip.contDiff.contDiffAt.comp y hQ.contDiffAt).clm_comp ha).sub contDiffAt_const)
  exact ⟨hs, hQ.contDiffAt, hy, he.self_of_nhds, localCurvature_intertwine ha hs hQ.contDiffAt he⟩

end MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
