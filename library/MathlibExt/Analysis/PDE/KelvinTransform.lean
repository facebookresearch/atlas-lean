/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Basic

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Harmonic functions and inversion in the unit sphere

Let `E` be a finite-dimensional real inner product space of dimension `n`, and let
`ι x = ‖x‖⁻² • x` be the inversion in the unit sphere of `E`. It exchanges the punctured interior of
the sphere, that is, the open unit ball without its centre, and the exterior of the sphere. For a
function `f` on `E` with values in a real normed space, we study
`x ↦ ‖x‖ ^ (2 - n) • f (ι x)`, usually called the Kelvin transform of `f` (not read; unverified).
We show that this operation multiplies the Laplacian by a power of the norm, up to composition with
`ι`, and hence preserves harmonicity away from the origin.

## Main definitions

* `MetaMathlibExt.kelvinTransform`: the function `x ↦ ‖x‖ ^ (2 - n) • f (ι x)`.

## Main results

* `MetaMathlibExt.laplacian_kelvinTransform`: if `f` is twice continuously differentiable at `ι x`
  and `x ≠ 0`, the Laplacian of the transform of `f` at `x` is `‖x‖ ^ (-n - 2) • Δ f (ι x)`.
* `MetaMathlibExt.harmonicAt_kelvinTransform_iff`: for `x ≠ 0`, the transform of `f` is harmonic
  at `x` if and only if `f` is harmonic at `ι x`.
* `MetaMathlibExt.harmonicOnNhd_kelvinTransform`: if `f` is harmonic on `U`, its transform is
  harmonic on `ι ⁻¹' U \ {0}`.
* `MetaMathlibExt.kelvinTransform_kelvinTransform`: transforming twice gives back `f` away from the
  origin.

## Implementation notes

The inversion is Mathlib's `EuclideanGeometry.inversion 0 1`, which is defined on all of `E` and
fixes `0`. The power of the norm is an integer power, with exponent `2 - (finrank ℝ E : ℤ)`. Hence
the value of the transform of `f` at `0` is `f 0` if this exponent is `0`, that is, in dimension
`2`, and it is `0` otherwise. The main results are stated away from the origin.

The main results hold in every finite dimension; in dimension `0` they are vacuous.

In dimension `2` the factor `‖x‖ ^ (2 - n)` is `1`, so the transform is just the composition with
`ι`, which is `z ↦ 1 / conj z` in the complex plane. In that dimension, the preservation of
harmonicity is not new: it already follows from the results of ATLAS on the composition of harmonic
functions in the plane, applied to `z ↦ 1 / conj z`. The formula for the Laplacian is a stronger,
quantitative statement, which does not follow from the preservation of harmonicity alone.

The transform of the constant function `1` is `‖x‖ ^ (2 - n)`, which for `n ≥ 3` is, up to a
constant factor, the classical fundamental solution of the Laplace equation. That this function is
harmonic away from the origin is already proved in ATLAS on Euclidean space of dimension `n > 2`;
here it is a corollary, `MetaMathlibExt.harmonicOnNhd_norm_zpow_two_sub_finrank`, stated for every
finite-dimensional real inner product space.

`MathlibExt.Analysis.PDE.EntireHeatThreshold.kelvin` defines the same transform for real-valued
functions on `EuclideanSpace ℝ (Fin N)`, with a real power of the norm.

The proof computes the second derivative of the transform in a fixed direction `e`, and sums over an
orthonormal basis. The terms containing `f` or its first derivative cancel because the exponent is
`2 - n`; the extra terms containing the second derivative at `ι x` in the direction `x`, which come
from the derivative of `ι`, cancel for every exponent.
-/

@[expose] public section

open EuclideanGeometry InnerProductSpace Laplacian Module
open scoped RealInnerProductSpace Topology

namespace MetaMathlibExt

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

/-- The function `x ↦ ‖x‖ ^ (2 - n) • f (ι x)` attached to `f : E → F`, where `n` is
`Module.finrank ℝ E`, the exponent is the integer `2 - (n : ℤ)`, and `ι` is the inversion in the
unit sphere of the real inner product space `E` centred at `0`. The definition does not assume that
`E` is finite-dimensional. -/
noncomputable def kelvinTransform (f : E → F) (x : E) : F :=
  ‖x‖ ^ (2 - (finrank ℝ E : ℤ)) • f (inversion 0 1 x)

/-- The inversion in the unit sphere centred at `0` maps `x` to `‖x‖⁻² • x`. -/
lemma inversion_zero_one_apply (x : E) : inversion (0 : E) 1 x = (‖x‖ ^ 2)⁻¹ • x := by
  simp [inversion]

/-- The transform of `f` at `x`, with the inversion written out. -/
lemma kelvinTransform_apply (f : E → F) (x : E) :
    kelvinTransform f x = ‖x‖ ^ (2 - (finrank ℝ E : ℤ)) • f ((‖x‖ ^ 2)⁻¹ • x) := by
  rw [kelvinTransform, inversion_zero_one_apply]

/-- The transform of a constant function `c` is `x ↦ ‖x‖ ^ (2 - n) • c`. -/
lemma kelvinTransform_const (c : F) :
    kelvinTransform (fun _ : E ↦ c) = fun x ↦ ‖x‖ ^ (2 - (finrank ℝ E : ℤ)) • c :=
  rfl

/-- In dimension `2`, the transform of `f` is the composition of `f` with the inversion in the unit
sphere. -/
lemma kelvinTransform_of_finrank_eq_two (h : finrank ℝ E = 2) (f : E → F) :
    kelvinTransform f = f ∘ inversion 0 1 := by
  ext x
  simp [kelvinTransform, h]

/-- The inversion in the unit sphere centred at `0` inverts the norm. -/
private lemma norm_inversion_zero_one (x : E) : ‖inversion (0 : E) 1 x‖ = ‖x‖⁻¹ := by
  simpa using dist_inversion_center (0 : E) x 1

/-- Applying the transform twice to `f` gives back `f` at every `x ≠ 0`. -/
theorem kelvinTransform_kelvinTransform (f : E → F) (hx : x ≠ 0) :
    kelvinTransform (kelvinTransform f) x = f x := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [kelvinTransform, kelvinTransform, inversion_inversion _ one_ne_zero,
    norm_inversion_zero_one, smul_smul, ← mul_zpow, mul_inv_cancel₀ h, one_zpow, one_smul]

/-- Derivative of an integer power of the norm away from `0`. -/
private lemma hasFDerivAt_norm_zpow (k : ℤ) (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ k) ((k * ‖x‖ ^ (k - 2)) • innerSL ℝ x) x := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 h)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    refine h2.congr_fderiv ?_
    ext v
    simp
    field_simp
  refine ((hasDerivAt_zpow k ‖x‖ (.inl h)).comp_hasFDerivAt x h1).congr_fderiv ?_
  rw [smul_smul, mul_assoc, ← zpow_neg_one, ← zpow_add₀ h]
  congr 3
  ring

/-- Derivative of the inversion in the unit sphere away from `0`, written as
`v ↦ ‖x‖⁻² • v - 2 ‖x‖⁻⁴ ⟪x, v⟫ • x`. -/
private lemma hasFDerivAt_inversion_zero_one (hx : x ≠ 0) :
    HasFDerivAt (inversion (0 : E) 1)
      ((‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E -
        (2 * ((‖x‖ ^ 2)⁻¹) ^ 2) • (innerSL ℝ x).smulRight x) x := by
  refine (hasFDerivAt_inversion (c := (0 : E)) (R := 1) hx).congr_fderiv ?_
  ext v
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [dist_zero_right, sub_zero, smul_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  match_scalars <;> field_simp

private lemma contDiffAt_norm_zpow (k : ℤ) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ k) x := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  exact ((analyticAt_id (𝕜 := ℝ) (z := ‖x‖)).zpow (n := k) h).contDiffAt.comp x
    (contDiffAt_norm ℝ hx)

private lemma contDiffAt_inversion_zero_one (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (inversion (0 : E) 1) x :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx

/-- If `f` is twice continuously differentiable at `ι x` and `x ≠ 0`, where `ι` is the inversion in
the unit sphere, then the transform of `f` is twice continuously differentiable at `x`. -/
lemma _root_.ContDiffAt.kelvinTransform (hf : ContDiffAt ℝ 2 f (inversion 0 1 x)) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (kelvinTransform f) x :=
  (contDiffAt_norm_zpow _ hx).smul (hf.comp x (contDiffAt_inversion_zero_one hx))

/-- First derivative of the transform at `x ≠ 0` in the direction `e`, with `m = 2 - n`. -/
private lemma fderiv_kelvinTransform_apply (hf : DifferentiableAt ℝ f (inversion 0 1 x))
    (hx : x ≠ 0) (m : ℤ) (hm : m = 2 - finrank ℝ E) (e : E) :
    fderiv ℝ (kelvinTransform f) x e =
      (m * ‖x‖ ^ (m - 2) * ⟪x, e⟫) • f (inversion 0 1 x) +
        ‖x‖ ^ (m - 2) • fderiv ℝ f (inversion 0 1 x) e -
        (2 * ‖x‖ ^ (m - 4) * ⟪x, e⟫) • fderiv ℝ f (inversion 0 1 x) x := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  subst hm
  have h1 := (hasFDerivAt_norm_zpow (2 - (finrank ℝ E : ℤ)) hx).smul
    (hf.hasFDerivAt.comp x (hasFDerivAt_inversion_zero_one hx))
  have h2 : fderiv ℝ (kelvinTransform f) x = _ := h1.fderiv
  rw [h2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
    ContinuousLinearMap.comp_apply, map_sub, map_smul, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, Function.comp_apply]
  rw [zpow_sub₀ h _ 2, zpow_sub₀ h _ 4]
  match_scalars <;> field_simp

/-- Second derivative of the transform at `x ≠ 0` in the direction `e`, with `m = 2 - n`. -/
private lemma fderiv_fderiv_kelvinTransform_apply (hf : ContDiffAt ℝ 2 f (inversion 0 1 x))
    (hx : x ≠ 0) (m : ℤ) (hm : m = 2 - finrank ℝ E) (e : E) :
    fderiv ℝ (fderiv ℝ (kelvinTransform f)) x e e =
      (m * ((m - 2) * ‖x‖ ^ (m - 4) * ⟪x, e⟫ ^ 2 + ‖x‖ ^ (m - 2) * ‖e‖ ^ 2)) •
          f (inversion 0 1 x) +
        ((2 * m - 4) * ‖x‖ ^ (m - 4)) • ⟪x, e⟫ • fderiv ℝ f (inversion 0 1 x) e -
        ((4 * m - 8) * ‖x‖ ^ (m - 6) * ⟪x, e⟫ ^ 2 + 2 * ‖x‖ ^ (m - 4) * ‖e‖ ^ 2) •
          fderiv ℝ f (inversion 0 1 x) x +
        ‖x‖ ^ (m - 4) • fderiv ℝ (fderiv ℝ f) (inversion 0 1 x) e e -
        (2 * ‖x‖ ^ (m - 6)) • ⟪x, e⟫ • (fderiv ℝ (fderiv ℝ f) (inversion 0 1 x) x e +
          fderiv ℝ (fderiv ℝ f) (inversion 0 1 x) e x) +
        (4 * ‖x‖ ^ (m - 8) * ⟪x, e⟫ ^ 2) • fderiv ℝ (fderiv ℝ f) (inversion 0 1 x) x x := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hι := hasFDerivAt_inversion_zero_one hx
  -- the directional derivative of the transform is given by the first-order formula near `x`
  have hev : (fun y ↦ fderiv ℝ (kelvinTransform f) y e) =ᶠ[𝓝 x] fun y ↦
      (m * ‖y‖ ^ (m - 2) * ⟪y, e⟫) • f (inversion 0 1 y) +
        ‖y‖ ^ (m - 2) • fderiv ℝ f (inversion 0 1 y) e -
        (2 * ‖y‖ ^ (m - 4) * ⟪y, e⟫) • fderiv ℝ f (inversion 0 1 y) y := by
    filter_upwards [hι.continuousAt.eventually (hf.eventually (by simp)),
      isOpen_ne.mem_nhds hx] with y hy hy0
    exact fderiv_kelvinTransform_apply (hy.differentiableAt two_ne_zero) hy0 m hm e
  have hK : DifferentiableAt ℝ (fderiv ℝ (kelvinTransform f)) x :=
    ((hf.kelvinTransform hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf1 := (hf.differentiableAt two_ne_zero).hasFDerivAt.comp x hι
  have hf2 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp x hι
  have ha : HasFDerivAt (fun y : E ↦ ⟪y, e⟫) (innerSL ℝ e) x := by
    simpa [real_inner_comm] using (innerSL ℝ e).hasFDerivAt (x := x)
  have hD := ((((hasFDerivAt_norm_zpow (m - 2) hx).const_mul (m : ℝ)).mul ha).smul hf1).add
    ((hasFDerivAt_norm_zpow (m - 2) hx).smul (hf2.clm_apply (hasFDerivAt_const e x))) |>.sub
    ((((hasFDerivAt_norm_zpow (m - 4) hx).const_mul (2 : ℝ)).mul ha).smul
      (hf2.clm_apply (hasFDerivAt_id x)))
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (kelvinTransform f) y e) x e =
      fderiv ℝ (fderiv ℝ (kelvinTransform f)) x e e := by
    rw [(hK.hasFDerivAt.clm_apply (hasFDerivAt_const e x)).fderiv]
    simp
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ (kelvinTransform f) y e) x = _ :=
    (hD.congr_of_eventuallyEq hev).fderiv
  rw [← h1, h2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
    ContinuousLinearMap.comp_apply, map_sub, map_smul, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, Function.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, id_eq, zero_add, Pi.mul_apply, real_inner_self_eq_norm_sq,
    show m - 2 - 2 = m - 4 by ring, show m - 4 - 2 = m - 6 by ring]
  rw [zpow_sub₀ h _ 2, zpow_sub₀ h _ 4, zpow_sub₀ h _ 6, zpow_sub₀ h _ 8]
  push_cast
  match_scalars <;> field_simp <;> ring

variable [FiniteDimensional ℝ E]

/-- Let `x ≠ 0` and let `ι` be the inversion in the unit sphere of a real inner product space of
finite dimension `n`. If `f` is twice continuously differentiable at `ι x`, then the Laplacian at
`x` of `y ↦ ‖y‖ ^ (2 - n) • f (ι y)` is `‖x‖ ^ (-n - 2)` times the Laplacian of `f` at `ι x`. -/
theorem laplacian_kelvinTransform (hf : ContDiffAt ℝ 2 f (inversion 0 1 x)) (hx : x ≠ 0) :
    Δ (kelvinTransform f) x =
      ‖x‖ ^ (-(finrank ℝ E : ℤ) - 2) • Δ f (inversion 0 1 x) := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 2 - finrank ℝ E := ⟨_, rfl⟩
  have hn : (finrank ℝ E : ℝ) = 2 - m := by rw [hm]; push_cast; ring
  let b := stdOrthonormalBasis ℝ E
  have hsq : ∑ i, ⟪x, b i⟫ ^ 2 = ‖x‖ ^ 2 := by
    simpa using b.sum_sq_norm_inner_left x
  have hsum (L : E →L[ℝ] F) : ∑ i, ⟪x, b i⟫ • L (b i) = L x := by
    conv_rhs => rw [← b.sum_repr x]
    simp [b.repr_apply_apply, real_inner_comm]
  have hB := hsum ((fderiv ℝ (fderiv ℝ f) (inversion 0 1 x)).flip x)
  simp only [ContinuousLinearMap.flip_apply] at hB
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    fderiv_fderiv_kelvinTransform_apply hf hx m hm, b.norm_eq_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
    ← Finset.mul_sum, smul_add, hsum, hB, hsq, one_pow, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
  rw [show -(finrank ℝ E : ℤ) - 2 = m - 4 by rw [hm]; ring]
  rw [zpow_sub₀ h _ 2, zpow_sub₀ h _ 4, zpow_sub₀ h _ 6, zpow_sub₀ h _ 8]
  match_scalars <;> field_simp <;> ring

/-- If `f` is harmonic at `ι x`, where `ι` is the inversion in the unit sphere and `x ≠ 0`, then the
transform of `f` is harmonic at `x`. -/
theorem harmonicAt_kelvinTransform (hf : HarmonicAt f (inversion 0 1 x)) (hx : x ≠ 0) :
    HarmonicAt (kelvinTransform f) x := by
  refine ⟨hf.1.kelvinTransform hx, ?_⟩
  filter_upwards [(contDiffAt_inversion_zero_one hx).continuousAt.eventually hf.eventually,
    isOpen_ne.mem_nhds hx] with y hy hy0
  rw [laplacian_kelvinTransform hy.1 hy0, hy.2.eq_of_nhds]
  simp

/-- For `x ≠ 0`, the transform of `f` is harmonic at `x` if and only if `f` is harmonic at `ι x`,
where `ι` is the inversion in the unit sphere. -/
theorem harmonicAt_kelvinTransform_iff (hx : x ≠ 0) :
    HarmonicAt (kelvinTransform f) x ↔ HarmonicAt f (inversion 0 1 x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ harmonicAt_kelvinTransform h hx⟩
  have hx' : inversion (0 : E) 1 x ≠ 0 := by simpa using hx
  have h1 : HarmonicAt (kelvinTransform (kelvinTransform f)) (inversion 0 1 x) :=
    harmonicAt_kelvinTransform (by rwa [inversion_inversion _ one_ne_zero]) hx'
  refine (harmonicAt_congr_nhds ?_).1 h1
  filter_upwards [isOpen_ne.mem_nhds hx'] with y hy using kelvinTransform_kelvinTransform f hy

/-- If `f` is harmonic at every point of a set `U`, then the transform of `f` is harmonic at every
nonzero point whose image under the inversion in the unit sphere lies in `U`. The set `U` need not
be open and may contain `0`. -/
theorem harmonicOnNhd_kelvinTransform {U : Set E} (hf : HarmonicOnNhd f U) :
    HarmonicOnNhd (kelvinTransform f) (inversion 0 1 ⁻¹' U \ {0}) :=
  fun _ hx ↦ harmonicAt_kelvinTransform (hf _ hx.1) hx.2

/-- If `f` is harmonic at every point of a set `U` that does not contain `0`, then the transform of
`f` is harmonic at every point of the image of `U` under the inversion in the unit sphere. -/
theorem harmonicOnNhd_kelvinTransform_image {U : Set E} (hf : HarmonicOnNhd f U)
    (hU : (0 : E) ∉ U) : HarmonicOnNhd (kelvinTransform f) (inversion 0 1 '' U) := by
  rintro _ ⟨y, hy, rfl⟩
  refine harmonicAt_kelvinTransform ?_ (by simpa using ne_of_mem_of_not_mem hy hU)
  rw [inversion_inversion _ one_ne_zero]
  exact hf y hy

/-- In a real inner product space of finite dimension `n`, the function `x ↦ ‖x‖ ^ (2 - n)` is
harmonic away from `0`: it is the transform of the constant function `1`. -/
theorem harmonicOnNhd_norm_zpow_two_sub_finrank :
    HarmonicOnNhd (fun x : E ↦ ‖x‖ ^ (2 - (finrank ℝ E : ℤ))) {0}ᶜ := fun x hx ↦ by
  simpa [kelvinTransform_const] using
    harmonicAt_kelvinTransform (harmonicAt_const (1 : ℝ)) (x := x) hx

end MetaMathlibExt
