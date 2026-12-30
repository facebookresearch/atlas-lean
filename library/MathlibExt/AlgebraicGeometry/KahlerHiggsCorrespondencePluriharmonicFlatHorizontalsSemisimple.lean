/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import MathlibExt.AlgebraicGeometry.ManifoldDifferentialFormsIntegrationTheory
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import MathlibExt.Geometry.Manifold.MFDeriv.VanishingDerivative

/-!
# Semisimplicity of flat bundles with a pluriharmonic metric

On a compact Kähler manifold, the horizontal sections of a flat smooth complex vector bundle with
a pluriharmonic Hermitian metric form a semisimple local system: every locally constant subsheaf
of finite rank has a retraction (`pluriharmonic_flat_horizontals_semisimple`).

The setting is that of `MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces`, which
credits its sources.

## Hypotheses that the proof does not use

The theorem keeps every hypothesis of its statement. The proof does not use four of them, whose
names start with an underscore.

* `_hflat`: the connection is flat. Flatness is what makes the horizontal sections a local system
  of the rank of the bundle, but the proof starts from the horizontal frames that the locally
  constant subsheaf provides.
* `_hcon` and `_hne`: the manifold is connected and nonempty. The proof works near each point and
  integrates over the whole manifold, and neither step needs this.
* `_hsc`: the manifold is second-countable. This follows from compactness, as finitely many charts
  cover the manifold.

Of the three equations in `IsPluriharmonic`, the proof uses only `∂̄_∇ θ = 0`, where `∇` is the
unitary part of the connection and `θ` is the `(1,0)` part of its self-adjoint part.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MeasureTheory Opposite Set TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoordinateFormIntegrals
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open scoped ComplexOrder ContDiff Manifold Matrix Matrix.Norms.Elementwise Topology

namespace MathlibExt.AlgebraicGeometry.PluriharmonicSemisimplicity

/-! ### Derivatives of matrix-valued functions -/

section MatrixCalculus

variable {E 𝕂 l m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕂] [Fintype l]
  [Fintype m] [Fintype n] {z : E}

private lemma contDiffAt_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiffAt ℝ ∞ f z) (w : E) : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ f y w) z :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- Composition with a linear map on a finite-dimensional space. -/
private lemma contDiffAt_linear {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →ₗ[ℝ] F')
    {f : E → F} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun y ↦ L (f y)) z ∧
      ∀ v, fderiv ℝ (fun y ↦ L (f y)) z v = L (fderiv ℝ f z v) :=
  ⟨L.toContinuousLinearMap.contDiff.contDiffAt.comp z hf, fun v ↦ congrArg (fun T ↦ T v)
    (L.toContinuousLinearMap.hasFDerivAt.comp z
      (hf.differentiableAt (by simp)).hasFDerivAt).fderiv⟩

private lemma contDiffAt_matrix_iff {A : E → Matrix l m 𝕂} :
    ContDiffAt ℝ ∞ A z ↔ ∀ i j, ContDiffAt ℝ ∞ (fun y ↦ A y i j) z :=
  contDiffAt_pi.trans (forall_congr' fun _ ↦ contDiffAt_pi)

private lemma fderiv_matrix_apply {A : E → Matrix l m 𝕂} (hA : ContDiffAt ℝ ∞ A z) (v : E) (i : l)
    (j : m) : fderiv ℝ (fun y ↦ A y i j) z v = fderiv ℝ A z v i j :=
  (contDiffAt_linear (Matrix.entryLinearMap ℝ 𝕂 i j) hA).2 v

private lemma contDiffAt_matrix_mul {A : E → Matrix l m 𝕂} {B : E → Matrix m n 𝕂}
    (hA : ContDiffAt ℝ ∞ A z) (hB : ContDiffAt ℝ ∞ B z) :
    ContDiffAt ℝ ∞ (fun y ↦ A y * B y) z :=
  contDiffAt_matrix_iff.2 fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ ↦
      (contDiffAt_matrix_iff.1 hA i k).mul (contDiffAt_matrix_iff.1 hB k j)

/-- The product rule. -/
private lemma fderiv_matrix_mul {A : E → Matrix l m 𝕂} {B : E → Matrix m n 𝕂}
    (hA : ContDiffAt ℝ ∞ A z) (hB : ContDiffAt ℝ ∞ B z) (v : E) :
    fderiv ℝ (fun y ↦ A y * B y) z v = fderiv ℝ A z v * B z + A z * fderiv ℝ B z v := by
  let μ : Matrix l m 𝕂 →L[ℝ] Matrix m n 𝕂 →L[ℝ] Matrix l n 𝕂 :=
    (LinearMap.mk₂ ℝ (fun X Y ↦ X * Y) (fun _ _ _ ↦ Matrix.add_mul _ _ _)
      (fun _ _ _ ↦ Matrix.smul_mul _ _ _) (fun _ _ _ ↦ Matrix.mul_add _ _ _)
      (fun _ _ _ ↦ Matrix.mul_smul _ _ _)).toContinuousBilinearMap
  have h := (μ.hasFDerivAt_of_bilinear (hA.differentiableAt (by simp)).hasFDerivAt
    (hB.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact (congrArg (fun T ↦ T v) h).trans (add_comm _ _)

private lemma contDiffAt_conjTranspose {A : E → Matrix l m 𝕂} (hA : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (fun y ↦ (A y)ᴴ) z ∧
      ∀ v, fderiv ℝ (fun y ↦ (A y)ᴴ) z v = (fderiv ℝ A z v)ᴴ :=
  contDiffAt_linear
    { toFun := fun X : Matrix l m 𝕂 ↦ Xᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c X ↦ by simp [Matrix.conjTranspose_smul] } hA

variable [DecidableEq n]

private lemma contDiffAt_matrix_det {A : E → Matrix n n 𝕂} (hA : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (fun y ↦ (A y).det) z := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
    (contDiffAt_prod fun i _ ↦ contDiffAt_matrix_iff.1 hA (σ i) i)

private lemma contDiffAt_matrix_inv {A : E → Matrix n n 𝕂} (hA : ContDiffAt ℝ ∞ A z)
    (h0 : (A z).det ≠ 0) : ContDiffAt ℝ ∞ (fun y ↦ (A y)⁻¹) z := by
  refine contDiffAt_matrix_iff.2 fun i j ↦ ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((contDiffAt_matrix_det hA).inv h0).mul
    (contDiffAt_matrix_det (contDiffAt_matrix_iff.2 fun a b ↦ ?_))
  by_cases h : a = j
  · subst h
    simpa using contDiffAt_const
  · simpa [Matrix.updateRow_ne h] using contDiffAt_matrix_iff.1 hA a b

private lemma fderiv_matrix_inv {A : E → Matrix n n 𝕂} (hA : ContDiffAt ℝ ∞ A z)
    (h0 : (A z).det ≠ 0) (v : E) :
    fderiv ℝ (fun y ↦ (A y)⁻¹) z v = -((A z)⁻¹ * fderiv ℝ A z v * (A z)⁻¹) := by
  have h1 : (fun y ↦ A y * (A y)⁻¹) =ᶠ[𝓝 z] fun _ ↦ 1 := by
    filter_upwards [(contDiffAt_matrix_det hA).continuousAt.eventually_ne h0] with y hy
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hy)
  have h2 := fderiv_matrix_mul hA (contDiffAt_matrix_inv hA h0) v
  rw [h1.fderiv_eq] at h2
  have h3 : (0 : Matrix n n 𝕂) = fderiv ℝ A z v * (A z)⁻¹ +
      A z * fderiv ℝ (fun y ↦ (A y)⁻¹) z v := by simpa using h2
  have h4 := congrArg ((A z)⁻¹ * ·) h3
  simp only [mul_zero, mul_add, ← mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0), one_mul] at h4
  exact (neg_eq_of_add_eq_zero_right h4.symm).symm

/-- Jacobi's formula at an invertible matrix, from the derivative of `s ↦ det (1 + s • M)`. -/
private lemma fderiv_matrix_det {A : E → Matrix n n 𝕂} (hA : ContDiffAt ℝ ∞ A z)
    (h0 : (A z).det ≠ 0) (v : E) :
    fderiv ℝ (fun y ↦ (A y).det) z v = (A z).det * ((A z)⁻¹ * fderiv ℝ A z v).trace := by
  set X := fderiv ℝ A z v
  have hd : DifferentiableAt ℝ (fun Y : Matrix n n 𝕂 ↦ Y.det) (A z) :=
    (contDiffAt_matrix_det contDiffAt_id).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun y ↦ (A y).det) z v = fderiv ℝ (fun Y ↦ Y.det) (A z) X :=
    congrArg (fun T ↦ T v)
      (hd.hasFDerivAt.comp z (hA.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h2 := ((Matrix.hasDerivAt_det_one_add_smul ((A z)⁻¹ * X)).scomp_of_eq (0 : ℝ)
    (RCLike.ofRealCLM (K := 𝕂)).hasDerivAt (by simp)).const_mul (A z).det
  have h3 : (fun s : ℝ ↦ (A z + s • X).det) = fun s : ℝ ↦
      (A z).det * (1 + (RCLike.ofRealCLM s : 𝕂) • ((A z)⁻¹ * X)).det := by
    funext s
    rw [← Matrix.det_mul, mul_add, mul_one, mul_smul_comm,
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 h0), RCLike.ofRealCLM_apply,
      RCLike.real_smul_eq_coe_smul (K := 𝕂)]
  rw [h1, HasDerivAt.unique (hd.hasFDerivAt.hasLineDerivAt X) (h3 ▸ h2)]
  simp

end MatrixCalculus

/-! ### Traces of products of positive matrices -/

section Trace

variable {𝕂 m n : Type*} [RCLike 𝕂] [Finite m] [Fintype n] {P Q : Matrix n n 𝕂}

private lemma eq_zero_of_conjTranspose_mul_mul (hP : P.PosDef) {N : Matrix n m 𝕂}
    (h : Nᴴ * P * N = 0) : N = 0 := by
  classical
  have := Fintype.ofFinite m
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  by_contra hv
  rw [Matrix.zero_mulVec] at hv
  have h1 := hP.dotProduct_mulVec_pos hv
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    h, Matrix.zero_mulVec, dotProduct_zero] at h1
  exact lt_irrefl _ h1

/-- The trace of the product of a positive definite matrix and a positive semidefinite matrix is
nonnegative, and it vanishes only if the second matrix does. -/
private lemma re_trace_mul (hP : P.PosDef) (hQ : Q.PosSemidef) :
    0 ≤ RCLike.re (P * Q).trace ∧ (RCLike.re (P * Q).trace = 0 → Q = 0) := by
  obtain ⟨k, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hQ
  have h1 : RCLike.re (P * ∑ i, Matrix.vecMulVec (v i) (star (v i))).trace =
      ∑ i, RCLike.re (star (v i) ⬝ᵥ P *ᵥ v i) := by
    rw [Finset.mul_sum, Matrix.trace_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have h2 : ∀ i, 0 ≤ RCLike.re (star (v i) ⬝ᵥ P *ᵥ v i) := fun i ↦
    hP.posSemidef.re_dotProduct_nonneg (v i)
  rw [h1]
  refine ⟨Finset.sum_nonneg fun i _ ↦ h2 i, fun h0 ↦ Finset.sum_eq_zero fun i hi ↦ ?_⟩
  have h3 : v i = 0 := by
    by_contra hne
    exact (hP.re_dotProduct_pos hne).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h2 i).1 h0 i hi)
  rw [h3, Matrix.zero_vecMulVec]

end Trace

/-! ### Matrix identities for a horizontal frame at a point -/

section Pointwise

variable {r k : ℕ}

/-- The derivative `dH` of the metric `H` when the connection form `a` has self-adjoint part `Ψ`. -/
private def MetricDeriv (a dH H Ψ : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  dH = H * a + aᴴ * H - (2 : ℂ) • (H * Ψ)

variable {a dH H Ψ π : Matrix (Fin r) (Fin r) ℂ} {S : Matrix (Fin r) (Fin k) ℂ}

/-- The derivative of `Sᴴ H` when `S` has derivative `-a S`. -/
private lemma deriv_star_mul (h : MetricDeriv a dH H Ψ) :
    (-(a * S))ᴴ * H + Sᴴ * dH = Sᴴ * H * a - (2 : ℂ) • (Sᴴ * H * Ψ) := by
  rw [h]
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.neg_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
  abel

/-- The derivative of the Gram matrix `Sᴴ H S`. -/
private lemma deriv_gram (h : MetricDeriv a dH H Ψ) :
    ((-(a * S))ᴴ * H + Sᴴ * dH) * S + Sᴴ * H * (-(a * S)) = -((2 : ℂ) • (Sᴴ * H * Ψ * S)) := by
  rw [deriv_star_mul h]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- The derivative of the projection `S K⁻¹ Sᴴ H`. -/
private lemma deriv_proj (h : MetricDeriv a dH H Ψ) {K : Matrix (Fin k) (Fin k) ℂ} :
    (-(a * S) * K⁻¹ + S * -(K⁻¹ * -((2 : ℂ) • (Sᴴ * H * Ψ * S)) * K⁻¹)) * (Sᴴ * H) +
      S * K⁻¹ * ((-(a * S))ᴴ * H + Sᴴ * dH) =
    -(a * (S * K⁻¹ * (Sᴴ * H)) - S * K⁻¹ * (Sᴴ * H) * a) +
      (2 : ℂ) • (S * K⁻¹ * (Sᴴ * H) * Ψ * (S * K⁻¹ * (Sᴴ * H)) - S * K⁻¹ * (Sᴴ * H) * Ψ) := by
  rw [deriv_star_mul h]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
    Matrix.smul_mul, neg_neg, Matrix.mul_assoc, smul_sub]
  abel

/-- The derivative of `tr (Ψ π)` when `π` has the derivative of `deriv_proj`. -/
private lemma trace_deriv (dΨ : Matrix (Fin r) (Fin r) ℂ) :
    (dΨ * π + Ψ * (-(a * π - π * a) + (2 : ℂ) • (π * Ψ * π - π * Ψ))).trace =
      ((dΨ + ((a - Ψ) * Ψ - Ψ * (a - Ψ))) * π).trace -
        2 * ((Ψ * Ψ * π).trace - (Ψ * π * Ψ * π).trace) := by
  have h1 : (Ψ * π * a).trace = (a * Ψ * π).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : (Ψ * π * Ψ).trace = (Ψ * Ψ * π).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp only [mul_add, mul_sub, mul_neg, add_mul, sub_mul, mul_smul_comm, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, h1, h2]
  ring

/-- For a self-adjoint `Ψ` and an orthogonal projection `π`, the number
`tr (Ψ Ψ π) - tr (Ψ π Ψ π)` is the squared norm of `(1 - π) Ψ π`. -/
private lemma trace_offDiagonal (hH : H.PosDef) (hΨ : Ψᴴ * H = H * Ψ) (hπ : πᴴ * H = H * π)
    (hπ2 : π * π = π) :
    0 ≤ ((Ψ * Ψ * π).trace - (Ψ * π * Ψ * π).trace).re ∧
      (((Ψ * Ψ * π).trace - (Ψ * π * Ψ * π).trace).re = 0 → Ψ * π = π * Ψ * π) := by
  have hu : IsUnit H.det := isUnit_iff_ne_zero.2 hH.det_pos.ne'
  set N := (1 - π) * Ψ * π with hN
  have h1 : (1 - π)ᴴ * H = H * (1 - π) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, hπ, mul_sub, one_mul,
      mul_one]
  have h2 : Nᴴ * H = H * (π * Ψ * (1 - π)) := by
    rw [hN, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      h1, ← Matrix.mul_assoc Ψᴴ, hΨ, Matrix.mul_assoc H, ← Matrix.mul_assoc πᴴ, hπ]
    simp only [Matrix.mul_assoc]
  have h3 : (1 - π) * (1 - π) = 1 - π := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hπ2, sub_self, sub_zero]
  have h4 : (H⁻¹ * (Nᴴ * H * N)).trace = (Ψ * Ψ * π).trace - (Ψ * π * Ψ * π).trace := by
    have h5 : π * Ψ * (1 - π) * ((1 - π) * Ψ * π) = π * (Ψ * Ψ * π) - π * (Ψ * π * Ψ * π) :=
      calc _ = π * Ψ * ((1 - π) * (1 - π)) * Ψ * π := by noncomm_ring
        _ = _ := by rw [h3]; noncomm_ring
    rw [h2, Matrix.mul_assoc H, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul, hN, h5,
      Matrix.trace_sub, Matrix.trace_mul_comm π, Matrix.trace_mul_comm π, Matrix.mul_assoc _ π π,
      Matrix.mul_assoc _ π π, hπ2]
  have h6 := re_trace_mul hH.inv (hH.posSemidef.conjTranspose_mul_mul_same N)
  rw [h4] at h6
  refine ⟨h6.1, fun h0 ↦ ?_⟩
  have h7 : Ψ * π - π * Ψ * π = N := by rw [hN]; noncomm_ring
  exact sub_eq_zero.1 (h7.trans (eq_zero_of_conjTranspose_mul_mul hH (h6.2 h0)))

/-- If `i X + Y = 0` with `X` and `Y` self-adjoint, then `X = 0`. -/
private lemma eq_zero_of_I_smul_add {X Y : Matrix (Fin r) (Fin r) ℂ} (hH : H.PosDef)
    (hX : Xᴴ * H = H * X) (hY : Yᴴ * H = H * Y) (h : Complex.I • X + Y = 0) : X = 0 := by
  have hu : IsUnit H.det := isUnit_iff_ne_zero.2 hH.det_pos.ne'
  have h1 : H * (-(Complex.I • X) + Y) = 0 := by
    have h2 := congrArg (fun Z ↦ Zᴴ * H) h
    simpa [Matrix.add_mul, hX, hY, Matrix.mul_add] using h2
  have h3 : -(Complex.I • X) + Y = 0 := by
    rw [← Matrix.nonsing_inv_mul_cancel_left _ (-(Complex.I • X) + Y) hu, h1, Matrix.mul_zero]
  have h4 : (2 * Complex.I) • X = 0 := by
    have h5 := congrArg₂ (· - ·) h h3
    simp only [sub_zero] at h5
    rw [← h5]
    module
  exact (smul_eq_zero.1 h4).resolve_left (by simp)

/-- The adjoint of a product of self-adjoint matrices. -/
private lemma adjoint_mul {X Y : Matrix (Fin r) (Fin r) ℂ} (hX : Xᴴ * H = H * X)
    (hY : Yᴴ * H = H * Y) : (X * Y)ᴴ * H = H * (Y * X) := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hX, ← Matrix.mul_assoc, hY, Matrix.mul_assoc]

end Pointwise

/-! ### The Gram matrix, the projection and the potential of a frame -/

section Gram

variable {X : Type*} {r k : ℕ}

/-- The Gram matrix of the columns of `S` for the metric `H`. -/
private def gram (H : X → Matrix (Fin r) (Fin r) ℂ) (S : X → Matrix (Fin r) (Fin k) ℂ) (x : X) :
    Matrix (Fin k) (Fin k) ℂ :=
  (S x)ᴴ * H x * S x

/-- The orthogonal projection onto the span of the columns of `S` for the metric `H`. -/
private noncomputable def proj (H : X → Matrix (Fin r) (Fin r) ℂ)
    (S : X → Matrix (Fin r) (Fin k) ℂ) (x : X) : Matrix (Fin r) (Fin r) ℂ :=
  S x * (gram H S x)⁻¹ * ((S x)ᴴ * H x)

/-- The logarithm of the Gram determinant of the columns of `S` for the metric `H`. -/
private noncomputable def logDet (H : X → Matrix (Fin r) (Fin r) ℂ)
    (S : X → Matrix (Fin r) (Fin k) ℂ) (x : X) : ℝ :=
  Real.log (gram H S x).det.re

variable {H : X → Matrix (Fin r) (Fin r) ℂ} {S : X → Matrix (Fin r) (Fin k) ℂ} {x : X}
  (hH : (H x).PosDef) (hS : Function.Injective (S x).mulVec)

include hH hS

private lemma posDef_gram : (gram H S x).PosDef := hH.conjTranspose_mul_mul_same hS

private lemma isUnit_det_gram : IsUnit (gram H S x).det :=
  isUnit_iff_ne_zero.2 (posDef_gram hH hS).det_pos.ne'

private lemma re_det_gram_pos :
    0 < (gram H S x).det.re ∧ ((gram H S x).det.re : ℂ) = (gram H S x).det := by
  have h := Complex.pos_iff.1 (posDef_gram hH hS).det_pos
  exact ⟨h.1, Complex.ext (by simp) (by simpa using h.2)⟩

private lemma proj_adjoint : (proj H S x)ᴴ * H x = H x * proj H S x := by
  have h1 : (H x)ᴴ = H x := hH.isHermitian
  have h2 : ((gram H S x)⁻¹)ᴴ = (gram H S x)⁻¹ := (posDef_gram hH hS).inv.isHermitian
  rw [proj]
  simp only [Matrix.conjTranspose_mul, h1, h2, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private lemma proj_mul_frame : proj H S x * S x = S x := by
  rw [proj, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_det_gram hH hS)

private lemma proj_mul_proj : proj H S x * proj H S x = proj H S x := by
  nth_rewrite 2 [proj]
  rw [← Matrix.mul_assoc _ _ ((S x)ᴴ * H x), ← Matrix.mul_assoc _ (S x), proj_mul_frame hH hS, proj]

private lemma frame_mul_proj : (S x)ᴴ * H x * proj H S x = (S x)ᴴ * H x := by
  rw [proj, ← Matrix.mul_assoc _ _ ((S x)ᴴ * H x), ← Matrix.mul_assoc _ (S x),
    show (S x)ᴴ * H x * S x = gram H S x from rfl, Matrix.mul_nonsing_inv _ (isUnit_det_gram hH hS),
    Matrix.one_mul]

end Gram

section Potential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r k m : ℕ}
  {a : E → E → Matrix (Fin r) (Fin r) ℂ} {H : E → Matrix (Fin r) (Fin r) ℂ}
  {S : E → Matrix (Fin r) (Fin k) ℂ} {z : E}

/-- The self-adjoint part `Ψ` of the connection form `a` for the metric `H`. -/
private noncomputable def selfAdj (a : E → E → Matrix (Fin r) (Fin r) ℂ)
    (H : E → Matrix (Fin r) (Fin r) ℂ) (z w : E) : Matrix (Fin r) (Fin r) ℂ :=
  (1 / 2 : ℂ) • (a z w - ((H z)⁻¹ * fderiv ℝ H z w - (H z)⁻¹ * (a z w)ᴴ * H z))

private lemma metricDeriv_selfAdj (hH : (H z).PosDef) (w : E) :
    MetricDeriv (a z w) (fderiv ℝ H z w) (H z) (selfAdj a H z w) := by
  have hu : IsUnit (H z).det := isUnit_iff_ne_zero.2 hH.det_pos.ne'
  rw [MetricDeriv, selfAdj, Matrix.mul_smul, smul_smul, Matrix.mul_sub, Matrix.mul_sub,
    ← Matrix.mul_assoc (H z), ← Matrix.mul_assoc (H z), ← Matrix.mul_assoc (H z),
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.one_mul]
  norm_num

/-- The covariant derivative of the self-adjoint part `Ψ(w')` in the direction `w`, for the
unitary part `a - Ψ` of the connection form. -/
private noncomputable def covDeriv (a : E → E → Matrix (Fin r) (Fin r) ℂ)
    (H : E → Matrix (Fin r) (Fin r) ℂ) (z w w' : E) : Matrix (Fin r) (Fin r) ℂ :=
  fderiv ℝ (fun y ↦ selfAdj a H y w') z w + ((a z w - selfAdj a H z w) * selfAdj a H z w' -
    selfAdj a H z w' * (a z w - selfAdj a H z w))

/-- The Levi form of `f` at `z`: the sum of the second derivatives in the directions `u` and
`i u`. -/
private noncomputable def levi (f : E → ℝ) (z u : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) z u u + fderiv ℝ (fderiv ℝ f) z (Complex.I • u) (Complex.I • u)

/-- At `z`, the columns of `S` are independent and horizontal for the connection form `a`, and `H`
is a metric. -/
private structure HorizontalFrameAt (a : E → E → Matrix (Fin r) (Fin r) ℂ)
    (H : E → Matrix (Fin r) (Fin r) ℂ) (S : E → Matrix (Fin r) (Fin k) ℂ) (z : E) : Prop where
  smooth_form : ∀ w, ContDiffAt ℝ ∞ (fun y ↦ a y w) z
  smooth_metric : ContDiffAt ℝ ∞ H z
  smooth_frame : ContDiffAt ℝ ∞ S z
  pos : (H z).PosDef
  horizontal : ∀ w, fderiv ℝ S z w = -(a z w * S z)
  inj : Function.Injective (S z).mulVec

namespace HorizontalFrameAt

section

variable (h : HorizontalFrameAt a H S z)

include h

private lemma smooth_star_mul : ContDiffAt ℝ ∞ (fun y ↦ (S y)ᴴ * H y) z :=
  contDiffAt_matrix_mul (contDiffAt_conjTranspose h.smooth_frame).1 h.smooth_metric

private lemma smooth_gram : ContDiffAt ℝ ∞ (gram H S) z :=
  contDiffAt_matrix_mul h.smooth_star_mul h.smooth_frame

private lemma smooth_gram_inv : ContDiffAt ℝ ∞ (fun y ↦ (gram H S y)⁻¹) z :=
  contDiffAt_matrix_inv h.smooth_gram (isUnit_det_gram h.pos h.inj).ne_zero

private lemma smooth_proj : ContDiffAt ℝ ∞ (proj H S) z :=
  contDiffAt_matrix_mul (contDiffAt_matrix_mul h.smooth_frame h.smooth_gram_inv) h.smooth_star_mul

private lemma smooth_logDet : ContDiffAt ℝ ∞ (logDet H S) z :=
  (Complex.reCLM.contDiff.contDiffAt.comp z (contDiffAt_matrix_det h.smooth_gram)).log
    (re_det_gram_pos h.pos h.inj).1.ne'

private lemma smooth_selfAdj (w : E) : ContDiffAt ℝ ∞ (fun y ↦ selfAdj a H y w) z := by
  have h1 := contDiffAt_matrix_inv h.smooth_metric h.pos.det_pos.ne'
  exact ((h.smooth_form w).sub ((contDiffAt_matrix_mul h1
    (contDiffAt_fderiv_apply h.smooth_metric w)).sub (contDiffAt_matrix_mul (contDiffAt_matrix_mul
      h1 (contDiffAt_conjTranspose (h.smooth_form w)).1) h.smooth_metric))).const_smul (1 / 2 : ℂ)

private lemma fderiv_star_mul (w : E) : fderiv ℝ (fun y ↦ (S y)ᴴ * H y) z w =
    (-(a z w * S z))ᴴ * H z + (S z)ᴴ * fderiv ℝ H z w := by
  have h1 := contDiffAt_conjTranspose h.smooth_frame
  rw [fderiv_matrix_mul h1.1 h.smooth_metric, h1.2, h.horizontal]

private lemma fderiv_gram (w : E) : fderiv ℝ (gram H S) z w =
    -((2 : ℂ) • ((S z)ᴴ * H z * selfAdj a H z w * S z)) := by
  rw [← deriv_gram (metricDeriv_selfAdj h.pos w)]
  exact (fderiv_matrix_mul h.smooth_star_mul h.smooth_frame w).trans
    (by rw [h.fderiv_star_mul, h.horizontal])

private lemma fderiv_proj (w : E) : fderiv ℝ (proj H S) z w =
    -(a z w * proj H S z - proj H S z * a z w) +
      (2 : ℂ) • (proj H S z * selfAdj a H z w * proj H S z - proj H S z * selfAdj a H z w) := by
  refine (fderiv_matrix_mul (contDiffAt_matrix_mul h.smooth_frame h.smooth_gram_inv)
    h.smooth_star_mul w).trans ?_
  rw [fderiv_matrix_mul h.smooth_frame h.smooth_gram_inv,
    fderiv_matrix_inv h.smooth_gram (isUnit_det_gram h.pos h.inj).ne_zero, h.horizontal,
    h.fderiv_gram, h.fderiv_star_mul]
  exact deriv_proj (metricDeriv_selfAdj h.pos w)

private lemma fderiv_logDet (w : E) :
    fderiv ℝ (logDet H S) z w = -2 * ((selfAdj a H z w * proj H S z).trace).re := by
  obtain ⟨h1, h2⟩ := re_det_gram_pos h.pos h.inj
  have h3 := ((Complex.reCLM.hasFDerivAt.comp z ((contDiffAt_matrix_det h.smooth_gram)
    |>.differentiableAt (by simp)).hasFDerivAt).log h1.ne').fderiv
  refine (congrArg (fun T ↦ T w) h3).trans ?_
  change (gram H S z).det.re⁻¹ • (fderiv ℝ (fun y ↦ (gram H S y).det) z w).re = _
  have h4 : ((gram H S z)⁻¹ * ((S z)ᴴ * H z * selfAdj a H z w * S z)).trace =
      (selfAdj a H z w * proj H S z).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace_mul_comm (selfAdj a H z w), proj]
    simp only [Matrix.mul_assoc]
  rw [fderiv_matrix_det h.smooth_gram (isUnit_det_gram h.pos h.inj).ne_zero, h.fderiv_gram, ← h2,
    Complex.re_ofReal_mul, smul_eq_mul, Complex.ofReal_re, inv_mul_cancel_left₀ h1.ne',
    Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, h4]
  simp

end

variable (h : ∀ᶠ y in 𝓝 z, HorizontalFrameAt a H S y)

include h

private lemma selfAdj_adjoint (w : E) :
    (selfAdj a H z w)ᴴ * H z = H z * selfAdj a H z w := by
  have hz := h.self_of_nhds
  have hH : (H z)ᴴ = H z := hz.pos.isHermitian
  have h1 : (fderiv ℝ H z w)ᴴ = fderiv ℝ H z w := by
    have h2 : (fun y ↦ (H y)ᴴ) =ᶠ[𝓝 z] H := by
      filter_upwards [h] with y hy using hy.pos.isHermitian
    rw [← (contDiffAt_conjTranspose hz.smooth_metric).2, h2.fderiv_eq]
  have h2 : H z * selfAdj a H z w =
      (1 / 2 : ℂ) • (H z * a z w + (a z w)ᴴ * H z - fderiv ℝ H z w) := by
    rw [metricDeriv_selfAdj (a := a) hz.pos w, sub_sub_cancel, smul_smul]
    norm_num
  have h3 : (selfAdj a H z w)ᴴ * H z = (H z * selfAdj a H z w)ᴴ := by
    rw [Matrix.conjTranspose_mul, hH]
  rw [h3, h2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, hH,
    Matrix.conjTranspose_conjTranspose, add_comm]
  norm_num

private lemma fderiv_fderiv_logDet (w : E) :
    fderiv ℝ (fderiv ℝ (logDet H S)) z w w = -2 * ((covDeriv a H z w w * proj H S z).trace).re +
      4 * ((selfAdj a H z w * selfAdj a H z w * proj H S z).trace -
        (selfAdj a H z w * proj H S z * selfAdj a H z w * proj H S z).trace).re := by
  have hz := h.self_of_nhds
  have h1 : fderiv ℝ (fderiv ℝ (logDet H S)) z w w =
      fderiv ℝ (fun y ↦ fderiv ℝ (logDet H S) y w) z w := by
    have h2 := (hz.smooth_logDet.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    rw [(h2.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).fderiv]
    simp
  have h2 : (fun y ↦ fderiv ℝ (logDet H S) y w) =ᶠ[𝓝 z]
      fun y ↦ -2 * ((selfAdj a H y w * proj H S y).trace).re := by
    filter_upwards [h] with y hy using hy.fderiv_logDet w
  have h3 := contDiffAt_matrix_mul (hz.smooth_selfAdj w) hz.smooth_proj
  have h4 := contDiffAt_linear (Matrix.traceLinearMap (Fin r) ℝ ℂ) h3
  have h5 := contDiffAt_linear ((-2 : ℝ) • (Complex.reCLM : ℂ →ₗ[ℝ] ℝ)) h4.1
  rw [h1, h2.fderiv_eq]
  refine (h5.2 w).trans ?_
  rw [h4.2, fderiv_matrix_mul (hz.smooth_selfAdj w) hz.smooth_proj, hz.fderiv_proj]
  change (-2 : ℝ) • (Matrix.trace (_ : Matrix (Fin r) (Fin r) ℂ)).re = _
  rw [trace_deriv, ← covDeriv]
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, smul_eq_mul]
  ring

/-- **The potential of a horizontal frame is plurisubharmonic.** If the self-adjoint part of the
connection is harmonic in the complex direction of `u`, then the Levi form of the potential is
nonnegative on `u`, and if it vanishes on `u`, then the self-adjoint part in the direction `u`
preserves the span of the frame. -/
private lemma levi_logDet (u : E) (hu : covDeriv a H z u u +
      covDeriv a H z (Complex.I • u) (Complex.I • u) = 0) :
    0 ≤ levi (logDet H S) z u ∧ (levi (logDet H S) z u = 0 →
      selfAdj a H z u * proj H S z = proj H S z * selfAdj a H z u * proj H S z) := by
  have hz := h.self_of_nhds
  have h1 := fun w ↦ trace_offDiagonal hz.pos (selfAdj_adjoint h w) (proj_adjoint hz.pos hz.inj)
    (proj_mul_proj hz.pos hz.inj)
  have h2 := congrArg (fun X ↦ ((X * proj H S z).trace).re) hu
  simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.zero_mul,
    Matrix.trace_zero, Complex.zero_re] at h2
  have h3 : levi (logDet H S) z u = _ := congrArg₂ (· + ·) (fderiv_fderiv_logDet h u)
    (fderiv_fderiv_logDet h (Complex.I • u))
  exact ⟨by linarith [(h1 u).1, (h1 (Complex.I • u)).1], fun h0 ↦ (h1 u).2
    (by linarith [(h1 u).1, (h1 (Complex.I • u)).1])⟩

/-- The covariant derivative of the self-adjoint part is self-adjoint. -/
private lemma covDeriv_adjoint (w w' : E) :
    (covDeriv a H z w w')ᴴ * H z = H z * covDeriv a H z w w' := by
  have hz := h.self_of_nhds
  have hd := hz.smooth_selfAdj w'
  have h1 : (fun y ↦ (selfAdj a H y w')ᴴ * H y) =ᶠ[𝓝 z] fun y ↦ H y * selfAdj a H y w' := by
    filter_upwards [h.eventually_nhds] with y hy using selfAdj_adjoint hy w'
  have h2 := congrArg (fun T ↦ T w) (h1.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_matrix_mul (contDiffAt_conjTranspose hd).1 hz.smooth_metric,
    fderiv_matrix_mul hz.smooth_metric hd, (contDiffAt_conjTranspose hd).2] at h2
  have h3 : fderiv ℝ H z w =
      (a z w - selfAdj a H z w)ᴴ * H z + H z * (a z w - selfAdj a H z w) := by
    rw [metricDeriv_selfAdj (a := a) hz.pos w, Matrix.conjTranspose_sub, Matrix.sub_mul,
      selfAdj_adjoint h w, Matrix.mul_sub]
    module
  have h4 := selfAdj_adjoint h w'
  rw [h3] at h2
  rw [covDeriv]
  set N := a z w - selfAdj a H z w
  set Ψ := selfAdj a H z w'
  set P := fderiv ℝ (fun y ↦ selfAdj a H y w') z w
  have h5 : Pᴴ * H z = (Nᴴ * H z + H z * N) * Ψ + H z * P - Ψᴴ * (Nᴴ * H z + H z * N) :=
    eq_sub_of_add_eq h2
  have h6 : Ψᴴ * (H z * N) = H z * Ψ * N := by rw [← Matrix.mul_assoc, h4]
  have h7 : Nᴴ * Ψᴴ * H z = Nᴴ * H z * Ψ := by rw [Matrix.mul_assoc, h4, Matrix.mul_assoc]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.sub_mul, h5, Matrix.mul_add Ψᴴ, h6, h7]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, ← Matrix.mul_assoc]
  abel

/-- If the self-adjoint part preserves the span of the frame, the coefficients in the frame of the
projection of a horizontal section `τ` have derivative zero. -/
private lemma fderiv_coefficients {τ : E → Matrix (Fin r) (Fin m) ℂ} (hτ : ContDiffAt ℝ ∞ τ z)
    (w : E) (hτ' : fderiv ℝ τ z w = -(a z w * τ z))
    (hP : selfAdj a H z w * proj H S z = proj H S z * selfAdj a H z w * proj H S z) :
    fderiv ℝ (fun y ↦ (gram H S y)⁻¹ * ((S y)ᴴ * H y) * τ y) z w = 0 := by
  have hz := h.self_of_nhds
  have hπ := proj_adjoint hz.pos hz.inj
  have h1 : proj H S z * selfAdj a H z w = proj H S z * selfAdj a H z w * proj H S z := by
    have h2 := adjoint_mul (selfAdj_adjoint h w) hπ
    have h3 : (proj H S z * selfAdj a H z w * proj H S z)ᴴ * H z =
        H z * (proj H S z * selfAdj a H z w * proj H S z) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, adjoint_mul hπ (selfAdj_adjoint h w),
        ← Matrix.mul_assoc, hπ, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hP, h3] at h2
    have h4 := congrArg ((H z)⁻¹ * ·) h2
    simp only [Matrix.nonsing_inv_mul_cancel_left _ _
      (isUnit_iff_ne_zero.2 hz.pos.det_pos.ne')] at h4
    exact h4.symm
  have h2 : (S z)ᴴ * H z * selfAdj a H z w = (S z)ᴴ * H z * selfAdj a H z w * proj H S z := by
    conv_lhs => rw [← frame_mul_proj hz.pos hz.inj, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, frame_mul_proj hz.pos hz.inj]
  have h3 : (gram H S z)⁻¹ * ((S z)ᴴ * H z * selfAdj a H z w * S z) * (gram H S z)⁻¹ *
      ((S z)ᴴ * H z) = (gram H S z)⁻¹ * ((S z)ᴴ * H z * selfAdj a H z w) := by
    conv_rhs => rw [h2, proj]
    simp only [Matrix.mul_assoc]
  have h4 : -((gram H S z)⁻¹ * -((2 : ℂ) • ((S z)ᴴ * H z * selfAdj a H z w * S z)) *
      (gram H S z)⁻¹) * ((S z)ᴴ * H z) =
      (2 : ℂ) • ((gram H S z)⁻¹ * ((S z)ᴴ * H z * selfAdj a H z w)) := by
    rw [← h3]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul]
  rw [fderiv_matrix_mul (contDiffAt_matrix_mul hz.smooth_gram_inv hz.smooth_star_mul) hτ,
    fderiv_matrix_mul hz.smooth_gram_inv hz.smooth_star_mul,
    fderiv_matrix_inv hz.smooth_gram (isUnit_det_gram hz.pos hz.inj).ne_zero, hz.fderiv_gram,
    hz.fderiv_star_mul, deriv_star_mul (metricDeriv_selfAdj hz.pos w), hτ', h4]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

end HorizontalFrameAt

/-! ### The pluriharmonic equation in one complex direction -/

/-- The `(1,0)` part `θ` of the self-adjoint part of the connection form. -/
private noncomputable def theta (a : E → E → Matrix (Fin r) (Fin r) ℂ)
    (H : E → Matrix (Fin r) (Fin r) ℂ) (z w : E) : Matrix (Fin r) (Fin r) ℂ :=
  (1 / 2 : ℂ) • (selfAdj a H z w - Complex.I • selfAdj a H z (Complex.I • w))

/-- The covariant exterior derivative of `θ` for the unitary part of the connection form. -/
private noncomputable def covExterior (a : E → E → Matrix (Fin r) (Fin r) ℂ)
    (H : E → Matrix (Fin r) (Fin r) ℂ) (z u v : E) : Matrix (Fin r) (Fin r) ℂ :=
  fderiv ℝ (fun y ↦ theta a H y v) z u - fderiv ℝ (fun y ↦ theta a H y u) z v +
    (a z u - selfAdj a H z u) * theta a H z v - (a z v - selfAdj a H z v) * theta a H z u +
    theta a H z u * (a z v - selfAdj a H z v) - theta a H z v * (a z u - selfAdj a H z u)

/-- If the `(1,1)` part of the covariant exterior derivative of `θ` vanishes on `u` and `i u`, then
the self-adjoint part is harmonic in the complex direction of `u`. -/
private lemma HorizontalFrameAt.covDeriv_add_covDeriv_eq_zero
    (h : ∀ᶠ y in 𝓝 z, HorizontalFrameAt a H S y) (ha : ∀ y w, a y (-w) = -a y w) (u : E)
    (hF : (1 / 2 : ℂ) • (covExterior a H z u (Complex.I • u) +
      covExterior a H z (Complex.I • u) (Complex.I • Complex.I • u)) = 0) :
    covDeriv a H z u u + covDeriv a H z (Complex.I • u) (Complex.I • u) = 0 := by
  have hz := h.self_of_nhds
  have hII : Complex.I • Complex.I • u = -u := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hII' : ∀ X : Matrix (Fin r) (Fin r) ℂ, Complex.I • Complex.I • X = -X := fun X ↦ by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hΨ : ∀ y w, selfAdj a H y (-w) = -selfAdj a H y w := fun y w ↦ by
    simp only [selfAdj, ha, map_neg, Matrix.conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul]
    module
  have hθ : ∀ y w, theta a H y (-w) = -theta a H y w := fun y w ↦ by
    rw [theta, theta, smul_neg, hΨ, hΨ]
    module
  -- `θ` is complex-linear in the direction `u`
  have hθI : ∀ y, theta a H y (Complex.I • u) = Complex.I • theta a H y u := fun y ↦ by
    rw [theta, theta, hII, hΨ, smul_comm Complex.I (1 / 2 : ℂ), smul_sub Complex.I, hII']
    module
  have hd := fun w ↦ (hz.smooth_selfAdj w).differentiableAt (by simp)
  have hdθ : ∀ w v, HasFDerivAt (fun y ↦ theta a H y w) (fderiv ℝ (fun y ↦ theta a H y w) z) z ∧
      fderiv ℝ (fun y ↦ theta a H y w) z v = (1 / 2 : ℂ) •
        (fderiv ℝ (fun y ↦ selfAdj a H y w) z v -
          Complex.I • fderiv ℝ (fun y ↦ selfAdj a H y (Complex.I • w)) z v) := fun w v ↦ by
    have h1 := ((hd w).hasFDerivAt.sub ((hd (Complex.I • w)).hasFDerivAt.const_smul
      Complex.I)).const_smul (1 / 2 : ℂ)
    exact ⟨h1.differentiableAt.hasFDerivAt, congrArg (fun T ↦ T v) h1.fderiv⟩
  have h1 : covExterior a H z (Complex.I • u) (Complex.I • Complex.I • u) =
      covExterior a H z u (Complex.I • u) := by
    have h2 : fderiv ℝ (fun y ↦ theta a H y (-u)) z (Complex.I • u) =
        -fderiv ℝ (fun y ↦ theta a H y u) z (Complex.I • u) := by
      simp only [hθ, fderiv_fun_neg]
      rfl
    rw [hII, covExterior, covExterior, h2, hθ, map_neg, ha, hΨ]
    noncomm_ring
  have h2 : (2 : ℂ) • covExterior a H z u (Complex.I • u) = 0 := by
    rw [h1, ← two_smul ℂ, smul_smul] at hF
    rw [show covExterior a H z u (Complex.I • u) = 0 by simpa using hF, smul_zero]
  have hQ := HorizontalFrameAt.covDeriv_adjoint h
  refine eq_zero_of_I_smul_add hz.pos
    (Y := covDeriv a H z u (Complex.I • u) - covDeriv a H z (Complex.I • u) u)
    (by rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hQ, hQ])
    (by rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hQ, hQ]) ?_
  have h3 : fderiv ℝ (fun y ↦ theta a H y (Complex.I • u)) z u =
      Complex.I • fderiv ℝ (fun y ↦ theta a H y u) z u := by
    simp only [hθI]
    exact congrArg (fun T ↦ T u) ((hdθ u u).1.const_smul Complex.I).fderiv
  rw [← h2, covExterior, hθI, h3, (hdθ u _).2, (hdθ u _).2, theta]
  simp only [covDeriv]
  generalize fderiv ℝ (fun y ↦ selfAdj a H y u) z u = P₁
  generalize fderiv ℝ (fun y ↦ selfAdj a H y (Complex.I • u)) z u = P₂
  generalize fderiv ℝ (fun y ↦ selfAdj a H y u) z (Complex.I • u) = P₃
  generalize fderiv ℝ (fun y ↦ selfAdj a H y (Complex.I • u)) z (Complex.I • u) = P₄
  generalize a z u - selfAdj a H z u = N₁
  generalize a z (Complex.I • u) - selfAdj a H z (Complex.I • u) = N₂
  generalize selfAdj a H z u = Ψ₁
  generalize selfAdj a H z (Complex.I • u) = Ψ₂
  simp only [smul_sub, smul_add, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

end Potential

/-! ### The flux form of a closed nondegenerate two-form and a one-form -/

section Flux

/-- The index identity behind the vanishing of the divergence of `√(det W) W⁻¹` for a closed
two-form with matrix `W`; here `V = W⁻¹`, and `T i` is the derivative of `W` in the `i`-th
direction. -/
private lemma sum_mul_mul_of_cyclic {ι : Type*} [Fintype ι] (V : Matrix ι ι ℝ)
    (T : ι → Matrix ι ι ℝ) (hV : ∀ i j, V i j = -V j i) (hT : ∀ i a b, T i a b = -T i b a)
    (hcl : ∀ i a b, T i a b + T a b i + T b i a = 0) (j : ι) :
    ∑ i, (V * T i * V) i j = (1 / 2) * ∑ i, (V * T i).trace * V i j := by
  have h0 : ∑ i, (V * T i * V) i j = ∑ i, ∑ a, ∑ b, V i a * T i a b * V b j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have h1 : ∑ i, (V * T i).trace * V i j = ∑ i, ∑ a, ∑ b, V b a * T i a b * V i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h0, h1]
  set A := ∑ i, ∑ a, ∑ b, V i a * T i a b * V b j with hA
  set R := ∑ i, ∑ a, ∑ b, V b a * T i a b * V i j with hR
  have h2 : ∑ i, ∑ a, ∑ b, V i a * T a b i * V b j = A := by
    rw [hA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hV a i, hT i b a]
    ring
  have h3 : ∑ i, ∑ a, ∑ b, V i a * T b i a * V b j = -R := by
    calc _ = ∑ b, ∑ i, ∑ a, V i a * T b i a * V b j :=
          (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ b, ∑ a, ∑ i, V i a * T b i a * V b j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = -R := by
        simp only [hR, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hT i b a]
        ring
  have h4 : A + A + -R = 0 := by
    nth_rewrite 2 [← h2]
    simp only [← h3, hA, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun b _ ↦ ?_
    linear_combination (V i a * V b j) * hcl i a b
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}
  (b : Module.Basis (Fin (p + 1)) ℝ E)

/-- The matrix of a two-form in the basis `b`. -/
private noncomputable def formMatrix (η : E [⋀^Fin 2]→L[ℝ] ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ η ![b i, b j]

/-- The coordinates `√(det W) W⁻¹ μ` of the vector that a two-form with matrix `W` associates to
the one-form `μ`. -/
private noncomputable def fluxVector (η : E [⋀^Fin 2]→L[ℝ] ℝ) (μ : E →L[ℝ] ℝ) :
    Fin (p + 1) → ℝ :=
  √(formMatrix b η).det • ((formMatrix b η)⁻¹ *ᵥ fun j ↦ μ (b j))

/-- The determinant in the basis `b`, as a continuous alternating map. -/
private noncomputable def volumeForm : E [⋀^Fin (p + 1)]→L[ℝ] ℝ :=
  { b.det with
    cont := by
      have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
      change Continuous fun v ↦ b.det v
      simp only [Module.Basis.det_apply]
      refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
      exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (continuous_apply j) }

/-- The form of degree `p` obtained by contracting the volume form with the vector of coordinates
`fluxVector b η μ`. -/
private noncomputable def fluxForm (η : E [⋀^Fin 2]→L[ℝ] ℝ) (μ : E →L[ℝ] ℝ) : E [⋀^Fin p]→L[ℝ] ℝ :=
  (volumeForm b).curryLeft (b.equivFun.symm (fluxVector b η μ))

private lemma fluxForm_apply (η : E [⋀^Fin 2]→L[ℝ] ℝ) (μ : E →L[ℝ] ℝ) (v : Fin p → E) :
    fluxForm b η μ v = b.det (Matrix.vecCons (b.equivFun.symm (fluxVector b η μ)) v) :=
  rfl

/-- On the basis without its `i`-th vector, the flux form is the `i`-th coordinate of the vector up
to a sign. -/
private lemma fluxForm_removeNth (η : E [⋀^Fin 2]→L[ℝ] ℝ) (μ : E →L[ℝ] ℝ) (i : Fin (p + 1)) :
    fluxForm b η μ (i.removeNth b) = (-1 : ℤ) ^ (i : ℕ) • fluxVector b η μ i := by
  have h1 := (b.det).neg_one_pow_smul_map_insertNth i (b.equivFun.symm (fluxVector b η μ))
    (i.removeNth b)
  have h2 : b.det (Function.update b i (b.equivFun.symm (fluxVector b η μ))) =
      b.repr (b.equivFun.symm (fluxVector b η μ)) i := by
    rw [Module.Basis.det_apply, Module.Basis.toMatrix_update, Module.Basis.toMatrix_self,
      ← Matrix.cramer_apply, Matrix.cramer_one]
    rfl
  rw [fluxForm_apply, ← h1, Fin.insertNth_removeNth, h2, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

private lemma apply_swap (η : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : η ![u, v] = -η ![v, u] := by
  have h : η (![v, u] ∘ Equiv.swap 0 1) = -η ![v, u] :=
    η.map_swap ![v, u] (i := 0) (j := 1) (by simp)
  rw [← h]
  congr 1
  ext k
  fin_cases k <;> simp

private lemma formMatrix_skew (η : E [⋀^Fin 2]→L[ℝ] ℝ) (i j : Fin (p + 1)) :
    formMatrix b η i j = -formMatrix b η j i :=
  apply_swap η _ _

private lemma formMatrix_inv_transpose (η : E [⋀^Fin 2]→L[ℝ] ℝ) :
    ((formMatrix b η)⁻¹)ᵀ = -(formMatrix b η)⁻¹ := by
  have h : (formMatrix b η)ᵀ = -formMatrix b η := by
    ext i j
    exact formMatrix_skew b η j i
  rw [Matrix.transpose_nonsing_inv, h]
  by_cases hu : IsUnit (formMatrix b η).det
  · refine Matrix.inv_eq_left_inv ?_
    rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hu]
  · have hu' : ¬IsUnit (-formMatrix b η).det := by rwa [← h, Matrix.det_transpose]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.nonsing_inv_apply_not_isUnit _ hu',
      neg_zero]

variable {η : E → E [⋀^Fin 2]→L[ℝ] ℝ} {μ : E → E →L[ℝ] ℝ} {z : E}

private lemma smooth_formMatrix (hη : ContDiffAt ℝ ∞ η z) :
    ContDiffAt ℝ ∞ (fun y ↦ formMatrix b (η y)) z :=
  contDiffAt_matrix_iff.2 fun i j ↦
    (ContinuousAlternatingMap.apply ℝ E ℝ ![b i, b j]).contDiff.contDiffAt.comp z hη

private lemma fderiv_formMatrix (hη : ContDiffAt ℝ ∞ η z) (v : E) :
    fderiv ℝ (fun y ↦ formMatrix b (η y)) z v = formMatrix b (fderiv ℝ η z v) := by
  ext i j
  rw [← fderiv_matrix_apply (smooth_formMatrix b hη)]
  exact congrArg (fun T ↦ T v) (((ContinuousAlternatingMap.apply ℝ E ℝ
    ![b i, b j]).hasFDerivAt.comp z (hη.differentiableAt (by simp)).hasFDerivAt).fderiv)

private lemma smooth_fluxVector (hη : ContDiffAt ℝ ∞ η z) (hμ : ContDiffAt ℝ ∞ μ z)
    (h0 : 0 < (formMatrix b (η z)).det) :
    ContDiffAt ℝ ∞ (fun y ↦ fluxVector b (η y) (μ y)) z := by
  have h1 := smooth_formMatrix b hη
  refine contDiffAt_pi.2 fun i ↦ ((contDiffAt_matrix_det h1).sqrt h0.ne').mul ?_
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ ↦ (contDiffAt_matrix_iff.1 (contDiffAt_matrix_inv h1 h0.ne') i j).mul
    (hμ.clm_apply contDiffAt_const)

private lemma smooth_fluxForm (hη : ContDiffAt ℝ ∞ η z) (hμ : ContDiffAt ℝ ∞ μ z)
    (h0 : 0 < (formMatrix b (η z)).det) :
    ContDiffAt ℝ ∞ (fun y ↦ fluxForm b (η y) (μ y)) z := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  exact (((volumeForm b).curryLeft.comp
    b.equivFun.symm.toLinearMap.toContinuousLinearMap).contDiff.contDiffAt).comp z
      (smooth_fluxVector b hη hμ h0)

/-- Closedness in terms of the matrices of the derivatives. -/
private lemma formMatrix_cyclic (hcl : extDeriv η z = 0) (i a c : Fin (p + 1)) :
    formMatrix b (fderiv ℝ η z (b i)) a c + formMatrix b (fderiv ℝ η z (b a)) c i +
      formMatrix b (fderiv ℝ η z (b c)) i a = 0 := by
  have h : ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • fderiv ℝ η z (![b i, b a, b c] j)
      (j.removeNth ![b i, b a, b c]) = 0 :=
    (ContinuousAlternatingMap.alternatizeUncurryFin_apply _ _).symm.trans
      (congrArg (fun T ↦ T ![b i, b a, b c]) hcl)
  have h0 : (0 : Fin 3).removeNth ![b i, b a, b c] = ![b a, b c] := by
    ext k; fin_cases k <;> rfl
  have h1 : (1 : Fin 3).removeNth ![b i, b a, b c] = ![b i, b c] := by
    ext k; fin_cases k <;> rfl
  have h2 : (2 : Fin 3).removeNth ![b i, b a, b c] = ![b i, b a] := by
    ext k; fin_cases k <;> rfl
  rw [Fin.sum_univ_three, h0, h1, h2] at h
  rw [formMatrix_skew b _ c i]
  simpa [formMatrix] using h

private lemma fderiv_fluxVector (hη : ContDiffAt ℝ ∞ η z) (hμ : ContDiffAt ℝ ∞ μ z)
    (h0 : 0 < (formMatrix b (η z)).det) (i : Fin (p + 1)) (v : E) :
    fderiv ℝ (fun y ↦ fluxVector b (η y) (μ y) i) z v = √(formMatrix b (η z)).det *
      ((1 / 2) * ((formMatrix b (η z))⁻¹ * formMatrix b (fderiv ℝ η z v)).trace *
          ∑ j, (formMatrix b (η z))⁻¹ i j * μ z (b j) +
        ∑ j, (-((formMatrix b (η z))⁻¹ * formMatrix b (fderiv ℝ η z v) *
            (formMatrix b (η z))⁻¹) i j * μ z (b j) +
          (formMatrix b (η z))⁻¹ i j * fderiv ℝ μ z v (b j))) := by
  have h1 := smooth_formMatrix b hη
  have h2 := contDiffAt_matrix_inv h1 h0.ne'
  set W := formMatrix b (η z) with hW
  set dW := formMatrix b (fderiv ℝ η z v)
  have h3 : ∀ j, HasFDerivAt (fun y ↦ (formMatrix b (η y))⁻¹ i j * μ y (b j))
      (W⁻¹ i j • (fderiv ℝ (fun y ↦ μ y (b j)) z) +
        μ z (b j) • fderiv ℝ (fun y ↦ (formMatrix b (η y))⁻¹ i j) z) z := fun j ↦
    ((contDiffAt_matrix_iff.1 h2 i j).differentiableAt (by simp)).hasFDerivAt.mul
      ((hμ.clm_apply contDiffAt_const).differentiableAt (by simp)).hasFDerivAt
  have h4 : fderiv ℝ (fun y ↦ fluxVector b (η y) (μ y) i) z v = _ := congrArg (fun T ↦ T v)
    ((((contDiffAt_matrix_det h1).differentiableAt (by simp)).hasFDerivAt.sqrt h0.ne').mul
      (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ h3 j)).fderiv
  have h5 : ∀ j, fderiv ℝ (fun y ↦ μ y (b j)) z v = fderiv ℝ μ z v (b j) := fun j ↦ by
    rw [((hμ.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (b j) z)).fderiv]
    simp
  have h6 : ∀ j, fderiv ℝ (fun y ↦ (formMatrix b (η y))⁻¹ i j) z v =
      -(W⁻¹ * dW * W⁻¹) i j := fun j ↦ by
    rw [fderiv_matrix_apply h2, fderiv_matrix_inv h1 h0.ne', fderiv_formMatrix b hη]
    rfl
  have h7 : 1 / (2 * √W.det) * W.det = 1 / 2 * √W.det := by
    have h8 := Real.sqrt_pos.2 h0
    nth_rewrite 2 [← Real.mul_self_sqrt h0.le]
    field_simp
  rw [h4]
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, h5, h6, fderiv_matrix_det h1 h0.ne',
    fderiv_formMatrix b hη, ← hW]
  rw [← mul_assoc (1 / (2 * √W.det)), h7, mul_add √W.det, add_comm]
  refine congrArg₂ (· + ·) (by ring) (congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring))

/-- **The exterior derivative of the flux form** for a closed two-form. -/
private lemma extDeriv_fluxForm (hη : ContDiffAt ℝ ∞ η z) (hμ : ContDiffAt ℝ ∞ μ z)
    (h0 : 0 < (formMatrix b (η z)).det) (hcl : extDeriv η z = 0) :
    extDeriv (fun y ↦ fluxForm b (η y) (μ y)) z b = √(formMatrix b (η z)).det *
      ∑ i, ∑ j, (formMatrix b (η z))⁻¹ i j * fderiv ℝ μ z (b i) (b j) := by
  rw [extDeriv_apply ((smooth_fluxForm b hη hμ h0).differentiableAt (by simp))]
  have h1 : ∀ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
      fderiv ℝ (fun y ↦ fluxForm b (η y) (μ y) (i.removeNth b)) z (b i) =
        fderiv ℝ (fun y ↦ fluxVector b (η y) (μ y) i) z (b i) := fun i ↦ by
    simp only [fluxForm_removeNth]
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h
    · simp [h]
    · simp [h, fderiv_fun_neg]
  rw [Finset.sum_congr rfl fun i _ ↦ (h1 i).trans (fderiv_fluxVector b hη hμ h0 i (b i)),
    ← Finset.mul_sum]
  congr 1
  have h2 := sum_mul_mul_of_cyclic (formMatrix b (η z))⁻¹
    (fun i ↦ formMatrix b (fderiv ℝ η z (b i)))
    (fun i j ↦ congrFun (congrFun (formMatrix_inv_transpose b (η z)) j) i)
    (fun i ↦ formMatrix_skew b _) (formMatrix_cyclic b hcl)
  simp only [Finset.sum_add_distrib]
  rw [← add_assoc, add_eq_right]
  have h3 : ∑ i, 1 / 2 * ((formMatrix b (η z))⁻¹ * formMatrix b (fderiv ℝ η z (b i))).trace *
      ∑ j, (formMatrix b (η z))⁻¹ i j * μ z (b j) =
      ∑ j, (1 / 2 * ∑ i, ((formMatrix b (η z))⁻¹ * formMatrix b (fderiv ℝ η z (b i))).trace *
        (formMatrix b (η z))⁻¹ i j) * μ z (b j) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h3, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← h2 j, ← Finset.sum_mul, ← add_mul, Finset.sum_neg_distrib, add_neg_cancel, zero_mul]

end Flux

/-! ### Positive forms of type `(1,1)` -/

section Positive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℕ}
  (b : Module.Basis (Fin (p + 1)) ℝ E)

/-- Multiplication by `i` as a real-linear map. -/
private noncomputable def mulI (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : E →ₗ[ℝ] E :=
  (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ

private lemma mulI_apply (v : E) : mulI E v = Complex.I • v :=
  rfl

/-- The matrix of multiplication by `i` in the basis `b`. -/
private noncomputable def matrixI : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  LinearMap.toMatrix b b (mulI E)

private lemma matrixI_mul_self : matrixI b * matrixI b = -1 := by
  have h : mulI E ∘ₗ mulI E = -LinearMap.id := by
    ext v
    simp [mulI_apply, smul_smul]
  rw [matrixI, ← LinearMap.toMatrix_comp b b b, h, map_neg, LinearMap.toMatrix_id]

private lemma det_matrixI_pos : 0 < (matrixI b).det := by
  have h1 : 0 ≤ (matrixI b).det := by
    rw [matrixI, LinearMap.det_toMatrix, mulI, LinearMap.det_restrictScalars,
      Algebra.norm_complex_apply]
    exact Complex.normSq_nonneg _
  refine lt_of_le_of_ne h1 fun h ↦ ?_
  have h2 := congrArg Matrix.det (matrixI_mul_self b)
  rw [Matrix.det_mul, ← h, mul_zero, Matrix.det_neg, Matrix.det_one, mul_one] at h2
  exact pow_ne_zero _ (by norm_num) h2.symm

/-- A two-form as a bilinear map. -/
private noncomputable def toBilin (η : E [⋀^Fin 2]→L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ η ![u, v])
    (fun u u' v ↦ η.toAlternatingMap.map_vecCons_add ![v] u u')
    (fun c u v ↦ η.toAlternatingMap.map_vecCons_smul ![v] c u)
    (fun u v v' ↦ by
      rw [apply_swap, apply_swap η u v, apply_swap η u v', ← neg_add]
      exact congrArg _ (η.toAlternatingMap.map_vecCons_add ![u] v v'))
    (fun c u v ↦ by
      rw [apply_swap, apply_swap η u v, smul_neg]
      exact congrArg _ (η.toAlternatingMap.map_vecCons_smul ![u] c v))

private lemma toBilin_apply (η : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : toBilin η u v = η ![u, v] :=
  rfl

private lemma formMatrix_eq (η : E [⋀^Fin 2]→L[ℝ] ℝ) :
    formMatrix b η = LinearMap.toMatrix₂ b b (toBilin η) := by
  ext i j
  rw [LinearMap.toMatrix₂_apply]
  rfl

section

variable {η : E [⋀^Fin 2]→L[ℝ] ℝ} (h11 : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
  (hpos : ∀ v, v ≠ 0 → 0 < η ![v, Complex.I • v])

include h11 hpos

/-- The matrix of the Riemannian metric `η(u, i v)` is positive definite. -/
private lemma posDef_formMatrix_mul : (formMatrix b η * matrixI b).PosDef := by
  rw [show formMatrix b η * matrixI b = LinearMap.toMatrix₂ b b ((toBilin η).compl₂ (mulI E)) by
    rw [LinearMap.toMatrix₂_compl₂ b b b, formMatrix_eq, matrixI]]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, LinearMap.toMatrix₂_apply, LinearMap.compl₂_apply,
      toBilin_apply, mulI_apply, star_trivial]
    rw [← h11, smul_smul, Complex.I_mul_I, neg_one_smul, apply_swap]
    have h := (toBilin η).map_neg₂ (b i) (Complex.I • b j)
    rw [toBilin_apply, toBilin_apply] at h
    rw [h, neg_neg]
  · have h : star x ⬝ᵥ LinearMap.toMatrix₂ b b ((toBilin η).compl₂ (mulI E)) *ᵥ x =
        η ![b.equivFun.symm x, Complex.I • b.equivFun.symm x] :=
      dotProduct_toMatrix₂_mulVec b b ((toBilin η).compl₂ (mulI E)) x x
    rw [h]
    exact hpos _ fun h0 ↦ hx (b.equivFun.symm.map_eq_zero_iff.1 h0)

private lemma formMatrix_inv :
    (formMatrix b η)⁻¹ = matrixI b * (formMatrix b η * matrixI b)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.2 (posDef_formMatrix_mul b h11 hpos).det_pos.ne')

private lemma det_formMatrix_pos : 0 < (formMatrix b η).det := by
  have h := (posDef_formMatrix_mul b h11 hpos).det_pos
  rw [Matrix.det_mul] at h
  exact (mul_pos_iff_of_pos_right (det_matrixI_pos b)).1 h

/-- **The contraction of a symmetric form with nonnegative Levi form is nonnegative**, and it
vanishes only if the Levi form does. -/
private lemma contraction_nonneg (F : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ u v, F u v = F v u)
    (hF : ∀ u, 0 ≤ F u u + F (Complex.I • u) (Complex.I • u)) :
    0 ≤ ∑ i, ∑ j, (formMatrix b η)⁻¹ i j * F (b i) (Complex.I • b j) ∧
      (∑ i, ∑ j, (formMatrix b η)⁻¹ i j * F (b i) (Complex.I • b j) = 0 →
        ∀ u, F u u + F (Complex.I • u) (Complex.I • u) = 0) := by
  set J := matrixI b with hJ
  set G := formMatrix b η * J with hG
  have hGp : G.PosDef := posDef_formMatrix_mul b h11 hpos
  have hV : (formMatrix b η)⁻¹ = J * G⁻¹ := formMatrix_inv b h11 hpos
  set Fm := LinearMap.toMatrix₂ b b F with hFm
  -- the matrix of the Levi form
  set L := LinearMap.toMatrix₂ b b (F + F.compl₁₂ (mulI E) (mulI E)) with hL
  have hLe : L = Fm + Jᵀ * Fm * J := by
    rw [hL, map_add, LinearMap.toMatrix₂_compl₁₂ b b b b]
    rfl
  have hsum : ∑ i, ∑ j, (formMatrix b η)⁻¹ i j * F (b i) (Complex.I • b j) =
      (((formMatrix b η)⁻¹)ᵀ * (Fm * J)).trace := by
    have h1 : Fm * J = LinearMap.toMatrix₂ b b (F.compl₂ (mulI E)) := by
      rw [LinearMap.toMatrix₂_compl₂ b b b, hFm, hJ, matrixI]
    rw [h1, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      LinearMap.toMatrix₂_apply, LinearMap.compl₂_apply, mulI_apply]
  have hGt : (G⁻¹)ᵀ = G⁻¹ := by
    have h := hGp.inv.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have h2 : (((formMatrix b η)⁻¹)ᵀ * (Fm * J)).trace = (G⁻¹ * (Jᵀ * Fm * J)).trace := by
    rw [hV, Matrix.transpose_mul, hGt]
    simp only [Matrix.mul_assoc]
  have h3 : (((formMatrix b η)⁻¹)ᵀ * (Fm * J)).trace = (G⁻¹ * Fm).trace := by
    rw [formMatrix_inv_transpose, hV, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc,
      Matrix.trace_mul_comm J, Matrix.mul_assoc, Matrix.mul_assoc, matrixI_mul_self]
    simp
  have h4 : 2 * ∑ i, ∑ j, (formMatrix b η)⁻¹ i j * F (b i) (Complex.I • b j) =
      (G⁻¹ * L).trace := by
    rw [hsum, two_mul, hLe, Matrix.mul_add, Matrix.trace_add]
    nth_rewrite 1 [h3]
    rw [h2]
  have hquad : ∀ x : Fin (p + 1) → ℝ, x ⬝ᵥ (L *ᵥ x) = F (b.equivFun.symm x) (b.equivFun.symm x) +
      F (Complex.I • b.equivFun.symm x) (Complex.I • b.equivFun.symm x) := fun x ↦
    dotProduct_toMatrix₂_mulVec b b (F + F.compl₁₂ (mulI E) (mulI E)) x x
  have hLp : L.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      simp only [hL, Matrix.conjTranspose_apply, LinearMap.toMatrix₂_apply, LinearMap.add_apply,
        LinearMap.compl₁₂_apply, star_trivial]
      rw [hsymm, hsymm (mulI E (b j))]
    · rw [star_trivial, hquad]
      exact hF _
  have h5 := re_trace_mul hGp.inv hLp
  simp only [RCLike.re_to_real, ← h4] at h5
  refine ⟨by linarith [h5.1], fun h0 u ↦ ?_⟩
  have h6 := hquad (b.equivFun u)
  rw [h5.2 (by rw [h0, mul_zero]), Matrix.zero_mulVec, dotProduct_zero,
    LinearEquiv.symm_apply_apply] at h6
  exact h6.symm

end

/-- The flux form is natural under linear maps of positive determinant, which also preserve the sign
of the determinant of the matrix of the two-form. -/
private lemma fluxForm_comp (η : E [⋀^Fin 2]→L[ℝ] ℝ) (μ : E →L[ℝ] ℝ) (L : E →L[ℝ] E)
    (hL : 0 < LinearMap.det (L : E →ₗ[ℝ] E)) (h0 : 0 < (formMatrix b η).det) :
    0 < (formMatrix b (η.compContinuousLinearMap L)).det ∧
    fluxForm b (η.compContinuousLinearMap L) (μ.comp L) =
      (fluxForm b η μ).compContinuousLinearMap L := by
  set A := LinearMap.toMatrix b b (L : E →ₗ[ℝ] E) with hA
  have hdA : A.det = LinearMap.det (L : E →ₗ[ℝ] E) := LinearMap.det_toMatrix b _
  have hu : IsUnit A.det := by
    rw [hdA]
    exact isUnit_iff_ne_zero.2 hL.ne'
  have hg : formMatrix b (η.compContinuousLinearMap L) = Aᵀ * formMatrix b η * A := by
    rw [formMatrix_eq b η, ← LinearMap.toMatrix₂_compl₁₂ b b b b]
    ext i j
    rw [LinearMap.toMatrix₂_apply, LinearMap.compl₁₂_apply, toBilin_apply, formMatrix,
      Matrix.of_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext k
    fin_cases k <;> rfl
  have hd : (formMatrix b (η.compContinuousLinearMap L)).det =
      A.det * A.det * (formMatrix b η).det := by
    rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hdpos : 0 < (formMatrix b (η.compContinuousLinearMap L)).det := by
    rw [hd, hdA]
    positivity
  refine ⟨hdpos, ?_⟩
  have hm : (fun j ↦ (μ.comp L) (b j)) = Aᵀ *ᵥ fun j ↦ μ (b j) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have h1 : L (b j) = ∑ i, A i j • b i := by
      refine (b.sum_repr (L (b j))).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hA, LinearMap.toMatrix_apply]
      rfl
    change μ (L (b j)) = _
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hs : √(formMatrix b (η.compContinuousLinearMap L)).det =
      A.det * √(formMatrix b η).det := by
    rw [hd, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (hdA ▸ hL.le)]
  have hc : A *ᵥ fluxVector b (η.compContinuousLinearMap L) (μ.comp L) =
      A.det • fluxVector b η μ := by
    rw [fluxVector, fluxVector, hs, hm, hg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, smul_smul]
    congr 2
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), Matrix.mul_one]
  have hv : L (b.equivFun.symm (fluxVector b (η.compContinuousLinearMap L) (μ.comp L))) =
      A.det • b.equivFun.symm (fluxVector b η μ) := by
    apply b.equivFun.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, ← hc]
    have h := LinearMap.toMatrix_mulVec_repr b b (L : E →ₗ[ℝ] E)
      (b.equivFun.symm (fluxVector b (η.compContinuousLinearMap L) (μ.comp L)))
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, fluxForm_apply, fluxForm_apply]
  have h1 := b.det_comp (L : E →ₗ[ℝ] E) (Matrix.vecCons (b.equivFun.symm
    (fluxVector b (η.compContinuousLinearMap L) (μ.comp L))) v)
  have h2 : (⇑(L : E →ₗ[ℝ] E)) ∘ Matrix.vecCons (b.equivFun.symm
      (fluxVector b (η.compContinuousLinearMap L) (μ.comp L))) v =
      Matrix.vecCons (A.det • b.equivFun.symm (fluxVector b η μ)) (L ∘ v) := by
    rw [← hv]
    ext k
    refine Fin.cases ?_ (fun k ↦ ?_) k <;> simp
  rw [h2, ← hdA, b.det.map_vecCons_smul, smul_eq_mul] at h1
  exact (mul_left_cancel₀ hu.ne_zero h1).symm

end Positive

/-! ### Charts -/

section Charts

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

local notation "𝓘ℝ" => 𝓘(ℝ, Coordinates n)

/-- The derivative of the inverse of the chart at `a`. -/
private noncomputable def symmDeriv (a : M) (z : Coordinates n) :
    Coordinates n →L[ℝ] Coordinates n :=
  mfderiv 𝓘ℝ 𝓘ℝ (extChartAt 𝓘ℝ a).symm z

private lemma chartDomain_top (a : M) :
    chartDomain ℝ (Coordinates n) M ⊤ a = (extChartAt 𝓘ℝ a).target := by
  ext z
  simp [chartDomain]

private lemma chartForm_apply {q : ℕ} (α : RoughForm ℝ (Coordinates n) M ⊤ q) {a : M}
    {z : Coordinates n} (hz : z ∈ (extChartAt 𝓘ℝ a).target) :
    chartForm ℝ (Coordinates n) M α a z = ContinuousAlternatingMap.compContinuousLinearMap
      (show Coordinates n [⋀^Fin q]→L[ℝ] ℝ from α ⟨(extChartAt 𝓘ℝ a).symm z, trivial⟩)
      (symmDeriv a z) :=
  dite_eq_left (chartDomain_top (n := n) a ▸ hz)

private lemma tendsto_symm (x : M) :
    Filter.Tendsto (extChartAt 𝓘ℝ x).symm (𝓝 (extChartAt 𝓘ℝ x x)) (𝓝 x) := by
  have h := continuousAt_extChartAt_symm'' (mem_extChartAt_target (I := 𝓘ℝ) x)
  rwa [ContinuousAt, extChartAt_to_inv] at h

/-- A function on the manifold is smooth at `x` if it is smooth in the chart at `x`. -/
private lemma contMDiffAt_of_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {x : M}
    (hf : ContDiffAt ℝ ∞ (f ∘ (extChartAt 𝓘ℝ x).symm) (extChartAt 𝓘ℝ x x)) :
    ContMDiffAt 𝓘ℝ 𝓘(ℝ, F) ∞ f x := by
  refine (ContMDiffAt.comp x hf.contMDiffAt (contMDiffAt_extChartAt (I := 𝓘ℝ)
    (n := ∞) (x := x))).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘ℝ) x] with y hy
  simp only [Function.comp_apply]
  rw [(extChartAt 𝓘ℝ x).left_inv hy]

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

private lemma mdifferentiableAt_symm {a : M} {z : Coordinates n}
    (hz : z ∈ (extChartAt 𝓘ℝ a).target) :
    MDifferentiableAt 𝓘ℝ 𝓘ℝ (extChartAt 𝓘ℝ a).symm z := by
  have : IsManifold 𝓘ℝ 1 M := .of_le (n := ∞) (by simp)
  have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘ℝ) (x := a) hz
  rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h

private lemma symmDeriv_center (x : M) :
    symmDeriv (n := n) x (extChartAt 𝓘ℝ x x) = ContinuousLinearMap.id ℝ (Coordinates n) := by
  have : IsManifold 𝓘ℝ 1 M := .of_le (n := ∞) (by simp)
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘ℝ) (x := x)
  rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h

/-- The chain rule in a chart. -/
private lemma fderiv_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    {a : M} {z : Coordinates n} (hz : z ∈ (extChartAt 𝓘ℝ a).target)
    (hf : MDifferentiableAt 𝓘ℝ 𝓘(ℝ, F) f ((extChartAt 𝓘ℝ a).symm z)) (v : Coordinates n) :
    fderiv ℝ (f ∘ (extChartAt 𝓘ℝ a).symm) z v =
      (show F from mfderiv 𝓘ℝ 𝓘(ℝ, F) f ((extChartAt 𝓘ℝ a).symm z) (symmDeriv a z v)) := by
  have h := mfderiv_comp z hf (mdifferentiableAt_symm hz)
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun T ↦ T v) h

private lemma smooth_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    {a x : M} (hx : x ∈ (extChartAt 𝓘ℝ a).source) (hf : ContMDiffAt 𝓘ℝ 𝓘(ℝ, F) ∞ f x) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt 𝓘ℝ a).symm) (extChartAt 𝓘ℝ a x) := by
  have h1 := (contMDiffOn_extChartAt_symm (I := 𝓘ℝ) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds ((extChartAt 𝓘ℝ a).map_source hx))
  have h2 : ContMDiffAt 𝓘ℝ 𝓘(ℝ, F) ∞ f ((extChartAt 𝓘ℝ a).symm (extChartAt 𝓘ℝ a x)) := by
    rwa [(extChartAt 𝓘ℝ a).left_inv hx]
  exact (h2.comp _ h1).contDiffAt

/-- The exterior derivative at `x`, read in the chart at `x`. -/
private lemma exteriorDerivative_center {q : ℕ} (α : RoughForm ℝ (Coordinates n) M ⊤ q) (x : M) :
    exteriorDerivative ℝ (Coordinates n) M α ⟨x, trivial⟩ =
      extDeriv (chartForm ℝ (Coordinates n) M α x) (extChartAt 𝓘ℝ x x) := by
  have : IsManifold 𝓘ℝ 1 M := .of_le (n := ∞) (by simp)
  simp only [exteriorDerivative, mfderiv_extChartAt_self, chartDomain_top]
  rw [extDerivWithin, fderivWithin_of_isOpen (isOpen_extChartAt_target x)
    (mem_extChartAt_target x)]
  rfl

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]

private lemma exists_symmDeriv_eq {a : M} {z : Coordinates n}
    (hz : z ∈ (extChartAt 𝓘ℝ a).target) :
    ∃ L : Coordinates n →L[ℂ] Coordinates n, symmDeriv a z = L.restrictScalars ℝ ∧
      LinearMap.det (L : Coordinates n →ₗ[ℂ] Coordinates n) ≠ 0 := by
  have : IsManifold 𝓘(ℂ, Coordinates n) 1 M := .of_le (n := ∞) (by simp)
  have h1 := (mdifferentiableAt_symm hz).hasMFDerivAt.2
  have hz' : z ∈ (extChartAt 𝓘(ℂ, Coordinates n) a).target := hz
  have h2 := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℂ, Coordinates n)) (x := a) hz'
  rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h2
  have h3 := h2.hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h1 h3
  let L : Coordinates n →L[ℂ] Coordinates n :=
    mfderiv 𝓘(ℂ, Coordinates n) 𝓘(ℂ, Coordinates n) (extChartAt 𝓘(ℂ, Coordinates n) a).symm z
  refine ⟨L, h1.unique (h3.restrictScalars ℝ), fun h0 ↦ ?_⟩
  have h4 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℂ, Coordinates n))
    (x := a) (y := (extChartAt 𝓘(ℂ, Coordinates n) a).symm z)
    ((extChartAt 𝓘(ℂ, Coordinates n) a).map_target hz')
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    (extChartAt 𝓘(ℂ, Coordinates n) a).right_inv hz'] at h4
  let L' : Coordinates n →L[ℂ] Coordinates n :=
    mfderiv 𝓘(ℂ, Coordinates n) 𝓘(ℂ, Coordinates n) (extChartAt 𝓘(ℂ, Coordinates n) a)
      ((extChartAt 𝓘(ℂ, Coordinates n) a).symm z)
  have h5 : (L : Coordinates n →ₗ[ℂ] Coordinates n) ∘ₗ (L' : Coordinates n →ₗ[ℂ] Coordinates n) =
      LinearMap.id := by
    ext1 v
    exact congrArg (fun T ↦ T v) h4
  have h6 := congrArg LinearMap.det h5
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h6
  exact zero_ne_one h6

private lemma symmDeriv_smul {a : M} {z : Coordinates n} (hz : z ∈ (extChartAt 𝓘ℝ a).target)
    (c : ℂ) (v : Coordinates n) : symmDeriv a z (c • v) = c • symmDeriv a z v := by
  obtain ⟨L, hL, -⟩ := exists_symmDeriv_eq hz
  rw [hL]
  exact L.map_smul c v

private lemma det_symmDeriv_pos {a : M} {z : Coordinates n} (hz : z ∈ (extChartAt 𝓘ℝ a).target) :
    0 < LinearMap.det (symmDeriv a z : Coordinates n →ₗ[ℝ] Coordinates n) := by
  obtain ⟨L, hL, h0⟩ := exists_symmDeriv_eq hz
  have h : LinearMap.det (symmDeriv a z : Coordinates n →ₗ[ℝ] Coordinates n) =
      Complex.normSq (LinearMap.det (L : Coordinates n →ₗ[ℂ] Coordinates n)) := by
    rw [hL, ← Algebra.norm_complex_apply, ← LinearMap.det_restrictScalars]
    rfl
  rw [h]
  exact Complex.normSq_pos.2 h0

end Charts

/-! ### Potentials on a compact Kähler manifold -/

section Kahler

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

local notation "𝓘ℝ" => 𝓘(ℝ, Coordinates n)

/-- Multiplication by `i` as a continuous real-linear map. -/
private noncomputable def mulIL (n : ℕ) : Coordinates n →L[ℝ] Coordinates n :=
  (Complex.I • ContinuousLinearMap.id ℂ (Coordinates n)).restrictScalars ℝ

/-- The one-form `df ∘ i` at a point. -/
private noncomputable def dcAt (f : M → ℝ) (x : M) : Coordinates n →L[ℝ] ℝ :=
  (show Coordinates n →L[ℝ] ℝ from mfderiv 𝓘ℝ 𝓘(ℝ, ℝ) f x).comp (mulIL n)

/-- The Levi form of `f` at `x`, computed in the chart at `x`. -/
private noncomputable def leviAt (f : M → ℝ) (x : M) (u : Coordinates n) : ℝ :=
  levi (f ∘ (extChartAt 𝓘ℝ x).symm) (extChartAt 𝓘ℝ x x) u

/-- A family of functions `f x`, each smooth at `x`, such that for every `y` near `x` the functions
`f y` and `f x` differ by a constant near `y`. -/
private structure IsPotentialFamily (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (f : M → M → ℝ) : Prop where
  smooth : ∀ x, ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ (f x) x
  compat : ∀ x, ∀ᶠ y in 𝓝 x, ∃ c : ℝ, f y =ᶠ[𝓝 y] fun t ↦ f x t + c

private lemma leviAt_congr {f f' : M → ℝ} {c : ℝ} {x : M} (hf : f =ᶠ[𝓝 x] fun t ↦ f' t + c)
    (u : Coordinates n) : leviAt f x u = leviAt f' x u := by
  have h1 : f ∘ (extChartAt 𝓘ℝ x).symm =ᶠ[𝓝 (extChartAt 𝓘ℝ x x)]
      fun z ↦ (f' ∘ (extChartAt 𝓘ℝ x).symm) z + c := (tendsto_symm x).eventually hf
  have h2 := (h1.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have h3 : fderiv ℝ (fun z ↦ (f' ∘ (extChartAt 𝓘ℝ x).symm) z + c) =
      fderiv ℝ (f' ∘ (extChartAt 𝓘ℝ x).symm) := funext fun z ↦ fderiv_add_const c
  rw [h3] at h2
  simp only [leviAt, levi, h2]

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

private lemma smooth_dcAt {f : M → M → ℝ} (hf : IsPotentialFamily n f) {a x : M}
    (hx : x ∈ (extChartAt 𝓘ℝ a).source) :
    ContDiffAt ℝ ∞ (fun z ↦ (fderiv ℝ (f x ∘ (extChartAt 𝓘ℝ a).symm) z).comp (mulIL n))
      (extChartAt 𝓘ℝ a x) :=
  ((smooth_comp_symm hx (hf.smooth x)).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]
  (η : KahlerStructure n M) {p : ℕ} (b : Module.Basis (Fin (p + 1)) ℝ (Coordinates n))
  {f : M → M → ℝ}

/-- The Kähler form at a point. -/
private noncomputable def kahlerAt (x : M) : Coordinates n [⋀^Fin 2]→L[ℝ] ℝ :=
  η.form.val.val ⟨x, trivial⟩

private lemma kahlerAt_I (x : M) (u v : Coordinates n) :
    kahlerAt η x ![Complex.I • u, Complex.I • v] = kahlerAt η x ![u, v] :=
  η.type x u v

private lemma kahlerAt_pos (x : M) (v : Coordinates n) (hv : v ≠ 0) :
    0 < kahlerAt η x ![v, Complex.I • v] :=
  η.positive x v hv

private lemma smooth_kahler {a : M} {z : Coordinates n} (hz : z ∈ (extChartAt 𝓘ℝ a).target) :
    ContDiffAt ℝ ∞ (chartForm ℝ (Coordinates n) M η.form.val.val a) z := by
  have h := η.form.val.property a
  rw [chartDomain_top] at h
  exact (h z hz).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)

private lemma det_kahler_pos {a : M} {z : Coordinates n} (hz : z ∈ (extChartAt 𝓘ℝ a).target) :
    0 < (formMatrix b (chartForm ℝ (Coordinates n) M η.form.val.val a z)).det := by
  rw [chartForm_apply _ hz]
  exact (fluxForm_comp b (kahlerAt η _) 0 (symmDeriv a z) (det_symmDeriv_pos hz)
    (det_formMatrix_pos b (kahlerAt_I η _) (kahlerAt_pos η _))).1

private lemma extDeriv_kahler (x : M) :
    extDeriv (chartForm ℝ (Coordinates n) M η.form.val.val x) (extChartAt 𝓘ℝ x x) = 0 := by
  have h1 : d ℝ (Coordinates n) M 2 η.form.val = 0 := η.form.property
  have h2 := congrArg (fun α : GlobalForms ℝ (Coordinates n) M 3 ↦ α.val ⟨x, trivial⟩) h1
  exact (exteriorDerivative_center η.form.val.val x).symm.trans h2

/-- The global form, of degree `p = 2n - 1`, made of the flux forms of the potentials `f x`. -/
private noncomputable def globalFlux (f : M → M → ℝ) : RoughForm ℝ (Coordinates n) M ⊤ p :=
  fun x ↦ fluxForm b (kahlerAt η x.val) (dcAt (f x.val) x.val)

/-- In a chart around `x`, the global form is the flux form of the single potential `f x`. -/
private lemma chartForm_globalFlux (hf : IsPotentialFamily n f) {a x : M}
    (hx : x ∈ (extChartAt 𝓘ℝ a).source) :
    chartForm ℝ (Coordinates n) M (globalFlux η b f) a =ᶠ[𝓝 (extChartAt 𝓘ℝ a x)] fun z ↦
      fluxForm b (chartForm ℝ (Coordinates n) M η.form.val.val a z)
        ((fderiv ℝ (f x ∘ (extChartAt 𝓘ℝ a).symm) z).comp (mulIL n)) := by
  have hz₀ := (extChartAt 𝓘ℝ a).map_source hx
  have hc : Filter.Tendsto (extChartAt 𝓘ℝ a).symm (𝓝 (extChartAt 𝓘ℝ a x)) (𝓝 x) := by
    have h := continuousAt_extChartAt_symm'' hz₀
    rwa [ContinuousAt, (extChartAt 𝓘ℝ a).left_inv hx] at h
  have : IsManifold 𝓘ℝ 1 M := .of_le (n := ∞) (by simp)
  have hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘ℝ 𝓘(ℝ, ℝ) 1 (f x) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 ((hf.smooth x).of_le (by simp))
  filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz₀, hc.eventually (hf.compat x),
    hc.eventually hs] with z hz ⟨c, hcz⟩ hsz
  rw [chartForm_apply _ hz, chartForm_apply _ hz]
  set y := (extChartAt 𝓘ℝ a).symm z
  have h1 := fluxForm_comp b (kahlerAt η y) (dcAt (f y) y) (symmDeriv a z) (det_symmDeriv_pos hz)
    (det_formMatrix_pos b (kahlerAt_I η y) (kahlerAt_pos η y))
  change (fluxForm b (kahlerAt η y) (dcAt (f y) y)).compContinuousLinearMap (symmDeriv a z) =
    fluxForm b ((kahlerAt η y).compContinuousLinearMap (symmDeriv a z)) _
  rw [← h1.2]
  congr 1
  ext v
  have h2 : MDifferentiableAt 𝓘ℝ 𝓘(ℝ, ℝ) (f x) y := hsz.mdifferentiableAt (by simp)
  change (show ℝ from mfderiv 𝓘ℝ 𝓘(ℝ, ℝ) (f y) y (Complex.I • symmDeriv a z v)) =
    fderiv ℝ (f x ∘ (extChartAt 𝓘ℝ a).symm) z (Complex.I • v)
  rw [fderiv_comp_symm hz h2 (Complex.I • v), symmDeriv_smul hz]
  have h3 := ((h2.hasMFDerivAt.add (hasMFDerivAt_const (I := 𝓘ℝ) (I' := 𝓘(ℝ, ℝ))
    c y)).congr_of_eventuallyEq hcz).mfderiv
  exact (congrArg (fun T ↦ (show ℝ from T (Complex.I • symmDeriv a z v))) h3).trans (add_zero _)

private lemma isSmooth_globalFlux (hf : IsPotentialFamily n f) :
    IsSmooth ℝ (Coordinates n) M (globalFlux η b f) := by
  intro a z hz
  rw [chartDomain_top] at hz
  have hx := (extChartAt 𝓘ℝ a).map_target hz
  have h1 := chartForm_globalFlux η b hf hx
  have h2 := smooth_dcAt hf hx
  rw [(extChartAt 𝓘ℝ a).right_inv hz] at h1 h2
  exact ((smooth_fluxForm b (smooth_kahler η hz) h2 (det_kahler_pos η b hz)).congr_of_eventuallyEq
    h1).contDiffWithinAt

/-- If the potentials have nonnegative Levi form, the exterior derivative of the global form is a
nonnegative multiple of the volume form, and it vanishes only where the Levi form does. -/
private lemma extDeriv_globalFlux_nonneg (hf : IsPotentialFamily n f) (x : M)
    (h0 : ∀ u : Coordinates n, 0 ≤ leviAt (f x) x u) :
    0 ≤ extDeriv (chartForm ℝ (Coordinates n) M (globalFlux η b f) x) (extChartAt 𝓘ℝ x x) b ∧
    (extDeriv (chartForm ℝ (Coordinates n) M (globalFlux η b f) x) (extChartAt 𝓘ℝ x x) b = 0 →
      ∀ u : Coordinates n, leviAt (f x) x u = 0) := by
  have hx := mem_extChartAt_source (I := 𝓘ℝ) x
  have hz := mem_extChartAt_target (I := 𝓘ℝ) x
  have h1 := extDeriv_fluxForm b (smooth_kahler η hz) (smooth_dcAt hf hx) (det_kahler_pos η b hz)
    (extDeriv_kahler η x)
  have hk : chartForm ℝ (Coordinates n) M η.form.val.val x (extChartAt 𝓘ℝ x x) =
      kahlerAt η x := by
    rw [chartForm_apply _ hz, symmDeriv_center]
    change (kahlerAt η ((extChartAt 𝓘ℝ x).symm
      (extChartAt 𝓘ℝ x x))).compContinuousLinearMap _ = _
    rw [extChartAt_to_inv]
    ext v
    rfl
  have hg := smooth_comp_symm hx (hf.smooth x)
  set g := f x ∘ (extChartAt 𝓘ℝ x).symm with hgdef
  have h2 : ∀ u v, fderiv ℝ (fun z ↦ (fderiv ℝ g z).comp (mulIL n)) (extChartAt 𝓘ℝ x x) u v =
      fderiv ℝ (fderiv ℝ g) (extChartAt 𝓘ℝ x x) u (Complex.I • v) := fun u v ↦
    congrArg (fun T ↦ T u v)
      ((((ContinuousLinearMap.compL ℝ (Coordinates n) (Coordinates n) ℝ).flip
        (mulIL n)).hasFDerivAt.comp _ ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt
          (by simp)).hasFDerivAt).fderiv)
  let F : Coordinates n →ₗ[ℝ] Coordinates n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v ↦ fderiv ℝ (fderiv ℝ g) (extChartAt 𝓘ℝ x x) u v)
    (fun u u' v ↦ by simp) (fun c u v ↦ by simp) (fun u v v' ↦ by simp) (fun c u v ↦ by simp)
  have h3 := contraction_nonneg b (kahlerAt_I η x) (kahlerAt_pos η x) F
    (fun u v ↦ (hg.isSymmSndFDerivAt (by simp)).eq u v) h0
  rw [(chartForm_globalFlux η b hf hx).extDeriv_eq, h1, hk]
  simp only [h2]
  have h4 := Real.sqrt_pos.2 (det_formMatrix_pos b (kahlerAt_I η x) (kahlerAt_pos η x))
  exact ⟨mul_nonneg h4.le h3.1, fun h ↦ h3.2 ((mul_eq_zero.1 h).resolve_left h4.ne')⟩

end Kahler

/-! ### Integration -/

section Stokes

/-- The standard real basis of `ℂⁿ`. -/
private noncomputable def realBasis (n : ℕ) : Module.Basis (Fin (n * 2)) ℝ (Coordinates n) :=
  (Complex.basisOneI.smulTower (EuclideanSpace.basisFun (Fin n) ℂ).toBasis).reindex
    ((Equiv.prodComm _ _).trans finProdFinEquiv)

private lemma realBasis_apply (n : ℕ) (j : Fin (n * 2)) :
    realBasis n j = standardRealFrame n j := by
  rw [realBasis, Module.Basis.reindex_apply, Module.Basis.smulTower_apply, standardRealFrame]
  simp only [Equiv.symm_trans_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  generalize finProdFinEquiv.symm j = q
  obtain ⟨q1, q2⟩ := q
  ext k
  fin_cases q2 <;> simp

/-- The standard real coordinates of `ℂⁿ`. -/
private noncomputable def realCoordinates (n : ℕ) : RealCoordinateMap n where
  map := (EuclideanSpace.equiv (Fin (n * 2)) ℝ).trans
    (realBasis n).equivFun.symm.toContinuousLinearEquiv
  basis j := by
    rw [← realBasis_apply]
    apply (realBasis n).equivFun.injective
    ext k
    simp

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

local notation "𝓘ℝ" => 𝓘(ℝ, Coordinates n)

private lemma apply_comp_basis {p : ℕ} (b : Module.Basis (Fin (p + 1)) ℝ (Coordinates n))
    (t : Coordinates n [⋀^Fin (p + 1)]→L[ℝ] ℝ) (L : Coordinates n →L[ℝ] Coordinates n) :
    t (L ∘ b) = LinearMap.det (L : Coordinates n →ₗ[ℝ] Coordinates n) * t b := by
  have h := b.det_comp (L : Coordinates n →ₗ[ℝ] Coordinates n) b
  rw [b.det_self, mul_one] at h
  refine (congrArg (fun s ↦ s (L ∘ b)) (t.toAlternatingMap.eq_smul_basis_det b)).trans ?_
  change t b * b.det ((L : Coordinates n →ₗ[ℝ] Coordinates n) ∘ b) = _
  rw [h, mul_comm]

private lemma chartForm_castForm {p q : ℕ} (h : p = q) (α : Forms n M p) (a : M)
    (z : Coordinates n) (v : Fin q → Coordinates n) :
    chartForm ℝ (Coordinates n) M (castForm n M h α).val a z v =
      chartForm ℝ (Coordinates n) M α.val a z (v ∘ Fin.cast h) := by subst h; rfl

private lemma continuousAt_chartDensity (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    (α : Forms n M (n * 2)) (i : Fin A.count) {z : RealCoordinates n}
    (hz : C.map z ∈ (extChartAt 𝓘ℝ (A.centre i)).target) :
    ContinuousAt (chartDensity n M C A α i) z := by
  have h1 : ContinuousAt (fun y ↦ A.weight i ((extChartAt 𝓘ℝ (A.centre i)).symm y)) (C.map z) :=
    ContinuousAt.comp (g := A.weight i) (A.smooth i).continuous.continuousAt
      (continuousAt_extChartAt_symm'' hz)
  have h2 := α.property (A.centre i)
  rw [chartDomain_top] at h2
  have h3 : ContinuousAt (fun y ↦ chartForm ℝ (Coordinates n) M α.val (A.centre i) y
      (standardRealFrame n)) (C.map z) :=
    ContinuousAt.comp
      (g := ContinuousAlternatingMap.apply ℝ (Coordinates n) ℝ (standardRealFrame n))
      (ContinuousLinearMap.continuous _).continuousAt
      (h2.continuousOn.continuousAt ((isOpen_extChartAt_target (A.centre i)).mem_nhds hz))
  exact ContinuousAt.comp (g := fun y ↦ A.weight i ((extChartAt 𝓘ℝ (A.centre i)).symm y) *
    chartForm ℝ (Coordinates n) M α.val (A.centre i) y (standardRealFrame n)) (h1.mul h3)
      C.map.continuous.continuousAt

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

private lemma exists_integrationAtlas [CompactSpace M] [T2Space M] :
    Nonempty (IntegrationAtlas n M) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M ↦ (chartAt (Coordinates n) x).source)
    (fun x ↦ (chartAt (Coordinates n) x).open_source)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source (Coordinates n) x⟩)
  let c : Fin t.card → M := fun i ↦ (t.equivFin.symm i).val
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘ℝ (M := M) isClosed_univ
    (fun i ↦ (chartAt (Coordinates n) (c i)).source)
    (fun i ↦ (chartAt (Coordinates n) (c i)).open_source) (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      refine mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, ?_⟩
      simpa [c] using hxy)
  exact ⟨{
    count := t.card
    centre := c
    weight := fun i ↦ ρ i
    smooth := fun i ↦ (ρ i).contMDiff
    nonnegative := fun i x ↦ ρ.nonneg i x
    sum_one := fun x ↦ by
      have h := ρ.sum_eq_one (mem_univ x)
      rwa [finsum_eq_sum_of_fintype] at h
    support := fun i ↦ by
      rw [extChartAt_source]
      exact hρ i
    compact := fun i ↦ isClosed_closure.isCompact }⟩

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]

/-- A top form which is nonnegative in the charts and has integral zero vanishes. -/
private lemma eq_zero_of_integral_eq_zero (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    (α : Forms n M (n * 2))
    (h0 : ∀ a z, 0 ≤ chartForm ℝ (Coordinates n) M α.val a z (standardRealFrame n))
    (hα : CoordinateFormIntegrals.integral n M C A α = 0) (x : M) :
    ∃ a, x ∈ (extChartAt 𝓘ℝ a).source ∧
      chartForm ℝ (Coordinates n) M α.val a (extChartAt 𝓘ℝ a x) (standardRealFrame n) = 0 := by
  have hI := WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted.integrationTheory n M C A
  have hd : ∀ i z, 0 ≤ chartDensity n M C A α i z := fun i z ↦
    mul_nonneg (A.nonnegative i _) (h0 _ _)
  obtain ⟨i, hi⟩ : ∃ i, 0 < A.weight i x := by
    by_contra hcon
    push Not at hcon
    have h1 := A.sum_one x
    rw [Finset.sum_eq_zero fun i _ ↦ le_antisymm (hcon i) (A.nonnegative i x)] at h1
    exact zero_ne_one h1
  have hxs : x ∈ (extChartAt 𝓘ℝ (A.centre i)).source := A.support i (subset_closure hi.ne')
  have hxt := (extChartAt 𝓘ℝ (A.centre i)).map_source hxs
  refine ⟨A.centre i, hxs, le_antisymm (not_lt.1 fun hpos ↦ ?_) (h0 _ _)⟩
  let z₁ := C.map.symm (extChartAt 𝓘ℝ (A.centre i) x)
  have hz₁ : C.map z₁ = extChartAt 𝓘ℝ (A.centre i) x := C.map.apply_symm_apply _
  have hpos' : 0 < chartDensity n M C A α i z₁ := by
    rw [chartDensity, hz₁, (extChartAt 𝓘ℝ (A.centre i)).left_inv hxs]
    exact mul_pos hi hpos
  have hc := continuousAt_chartDensity C A α i (z := z₁) (by rwa [hz₁])
  have h1 : ∫ z, chartDensity n M C A α i z = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ integral_nonneg (hd j)).1 hα i
      (Finset.mem_univ i)
  have h2 := Measure.dense_of_ae
    ((integral_eq_zero_iff_of_nonneg (hd i) (hI.integrable _ i)).1 h1)
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 (h2 z₁) _ (hc.eventually_const_lt hpos')
  exact lt_irrefl _ (lt_of_lt_of_eq hz1 hz2)

/-- The exterior derivative of the global form on the basis, in a chart. -/
private lemma chartForm_d_globalFlux (η : KahlerStructure n M) {p : ℕ}
    (b : Module.Basis (Fin (p + 1)) ℝ (Coordinates n)) {f : M → M → ℝ}
    (hf : IsPotentialFamily n f) {a : M} {z : Coordinates n}
    (hz : z ∈ (extChartAt 𝓘ℝ a).target) :
    chartForm ℝ (Coordinates n) M
        (d ℝ (Coordinates n) M p ⟨globalFlux η b f, isSmooth_globalFlux η b hf⟩).val a z b =
      LinearMap.det (symmDeriv a z : Coordinates n →ₗ[ℝ] Coordinates n) *
        extDeriv (chartForm ℝ (Coordinates n) M (globalFlux η b f) ((extChartAt 𝓘ℝ a).symm z))
          (extChartAt 𝓘ℝ ((extChartAt 𝓘ℝ a).symm z) ((extChartAt 𝓘ℝ a).symm z)) b := by
  rw [chartForm_apply _ hz, ← exteriorDerivative_center]
  exact apply_comp_basis b (show Coordinates n [⋀^Fin (p + 1)]→L[ℝ] ℝ from
    exteriorDerivative ℝ (Coordinates n) M (globalFlux η b f)
      ⟨(extChartAt 𝓘ℝ a).symm z, trivial⟩) (symmDeriv a z)

/-- **Plurisubharmonic potentials on a compact Kähler manifold are pluriharmonic**, also when they
are only defined locally up to additive constants. -/
private lemma leviAt_eq_zero [CompactSpace M] [T2Space M] (η : KahlerStructure n M)
    {f : M → M → ℝ} (hf : IsPotentialFamily n f)
    (h0 : ∀ x, ∀ u : Coordinates n, 0 ≤ leviAt (f x) x u) (x : M) (u : Coordinates n) :
    leviAt (f x) x u = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu : u = 0 := Subsingleton.elim _ _
    simp [leviAt, levi, hu]
  obtain ⟨p, hp⟩ : ∃ p, p + 1 = n * 2 := ⟨n * 2 - 1, by omega⟩
  let b : Module.Basis (Fin (p + 1)) ℝ (Coordinates n) := (realBasis n).reindex (finCongr hp.symm)
  have hb : standardRealFrame n ∘ Fin.cast hp = ⇑b := by
    ext1 j
    rw [Module.Basis.reindex_apply, realBasis_apply]
    rfl
  obtain ⟨A⟩ := exists_integrationAtlas (n := n) (M := M)
  let β : Forms n M p := ⟨globalFlux η b f, isSmooth_globalFlux η b hf⟩
  have hI := WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted.integrationTheory n M
    (realCoordinates n) A
  have hq := fun y ↦ extDeriv_globalFlux_nonneg η b hf y (h0 y)
  obtain ⟨a, hxs, ha⟩ := eq_zero_of_integral_eq_zero (realCoordinates n) A
    (castForm n M hp (d ℝ (Coordinates n) M p β)) (fun a z ↦ by
      by_cases hz : z ∈ (extChartAt 𝓘ℝ a).target
      · rw [chartForm_castForm, hb, chartForm_d_globalFlux η b hf hz]
        exact mul_nonneg (det_symmDeriv_pos hz).le (hq _).1
      · rw [chartForm, dite_eq_right (by rwa [chartDomain_top])]
        exact le_rfl) (hI.stokes p hp β) x
  have hxt := (extChartAt 𝓘ℝ a).map_source hxs
  rw [chartForm_castForm, hb, chartForm_d_globalFlux η b hf hxt,
    (extChartAt 𝓘ℝ a).left_inv hxs] at ha
  exact (hq x).2 ((mul_eq_zero.1 ha).resolve_left (det_symmDeriv_pos hxt).ne') u

end Stokes

/-! ### The connection and the metric in a chart -/

section Bundle

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] {r : ℕ}
  {B : SmoothComplexBundle n M r}

local notation "𝓘ℝ" => 𝓘(ℝ, Coordinates n)

private lemma isOpen_chartDomain (U : Opens M) (a : M) :
    IsOpen (chartDomain ℝ (Coordinates n) M U a) :=
  (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a) U.isOpen

private lemma center_mem_chartDomain {U : Opens M} {x : M} (hx : x ∈ U) :
    extChartAt 𝓘ℝ x x ∈ chartDomain ℝ (Coordinates n) M U x :=
  ⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩

/-- The connection form in the frame `i`, read in the chart at `a`. -/
private noncomputable def connForm (A : SmoothConnection B) (i : Fin B.count) (a : M)
    (z w : Coordinates n) : Matrices r :=
  chartConnectionMatrix B A.matrix i a z w

variable (h : HermitianMetric B) (A : SmoothConnection B) {i : Fin B.count} {a : M}
  {z : Coordinates n}

private lemma connForm_apply (hz : z ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) a)
    (w : Coordinates n) :
    connForm A i a z w = A.matrix i ((extChartAt 𝓘ℝ a).symm z) (symmDeriv a z w) := by
  rw [connForm, chartConnectionMatrix, dite_eq_left hz]
  rfl

private lemma smooth_connForm (hz : z ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) a)
    (w : Coordinates n) : ContDiffAt ℝ ∞ (fun y ↦ connForm A i a y w) z :=
  ((A.smooth i a).contDiffAt ((isOpen_chartDomain _ a).mem_nhds hz)).clm_apply contDiffAt_const

private lemma connForm_neg (z w : Coordinates n) : connForm A i a z (-w) = -connForm A i a z w :=
  map_neg (chartConnectionMatrix B A.matrix i a z) w

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

private lemma smooth_metric (hz : z ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) a) :
    ContDiffAt ℝ ∞ (h.matrix i ∘ (extChartAt 𝓘ℝ a).symm) z := by
  have h1 := smooth_comp_symm ((extChartAt 𝓘ℝ a).map_target hz.1)
    ((h.smooth i).contMDiffAt ((B.core.isOpen_baseSet i).mem_nhds hz.2))
  rwa [(extChartAt 𝓘ℝ a).right_inv hz.1] at h1

private lemma selfAdjointPart_chart (hz : z ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) a)
    (w : Coordinates n) :
    SmoothHarmonicBundleGeometry.selfAdjointPart B h A i ((extChartAt 𝓘ℝ a).symm z)
        (symmDeriv a z w) =
      selfAdj (connForm A i a) (h.matrix i ∘ (extChartAt 𝓘ℝ a).symm) z w := by
  have h1 := ((h.smooth i).contMDiffAt ((B.core.isOpen_baseSet i).mem_nhds hz.2))
  rw [SmoothHarmonicBundleGeometry.selfAdjointPart, adjointConnection, selfAdj,
    fderiv_comp_symm hz.1 (h1.mdifferentiableAt (by simp)), connForm_apply A hz,
    matrixDifferential, mfderivWithin_of_isOpen (B.core.isOpen_baseSet i) hz.2]
  rfl

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]

private lemma extractedTheta_chart (hz : z ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) a)
    (w : Coordinates n) :
    extractedTheta B h A i ((extChartAt 𝓘ℝ a).symm z) (symmDeriv a z w) =
      theta (connForm A i a) (h.matrix i ∘ (extChartAt 𝓘ℝ a).symm) z w := by
  rw [extractedTheta, typeOneZero, ← symmDeriv_smul hz.1, selfAdjointPart_chart h A hz,
    selfAdjointPart_chart h A hz, theta]

/-- The covariant exterior derivative of `θ` at a point, read in the chart at that point. -/
private lemma covariantExterior_center {x : M} (hx : x ∈ B.core.baseSet i) (u v : Coordinates n) :
    covariantExterior B (unitaryPart B h A) (extractedTheta B h A) i x u v =
      covExterior (connForm A i x) (h.matrix i ∘ (extChartAt 𝓘ℝ x).symm)
        (extChartAt 𝓘ℝ x x) u v := by
  have : IsManifold 𝓘ℝ 1 M := .of_le (n := ∞) (by simp)
  have hz : extChartAt 𝓘ℝ x x ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) x :=
    center_mem_chartDomain hx
  have hD : ∀ w : Coordinates n, symmDeriv x (extChartAt 𝓘ℝ x x) w = w := fun w ↦ by
    rw [symmDeriv_center]
    rfl
  have h1 : ∀ w, extractedTheta B h A i x w =
      theta (connForm A i x) (h.matrix i ∘ (extChartAt 𝓘ℝ x).symm) (extChartAt 𝓘ℝ x x) w :=
    fun w ↦ by
      have h2 := extractedTheta_chart h A hz w
      rwa [hD, extChartAt_to_inv] at h2
  have h2 : ∀ w, unitaryPart B h A i x w = connForm A i x (extChartAt 𝓘ℝ x x) w -
      selfAdj (connForm A i x) (h.matrix i ∘ (extChartAt 𝓘ℝ x).symm) (extChartAt 𝓘ℝ x x) w :=
    fun w ↦ by
      have h3 := selfAdjointPart_chart h A hz w
      have h4 := connForm_apply A hz w
      rw [hD, extChartAt_to_inv] at h3 h4
      rw [← h3, h4, unitaryPart, SmoothHarmonicBundleGeometry.selfAdjointPart]
      module
  have h3 : ∀ w w' : Coordinates n,
      fderivWithin ℝ (fun y ↦ chartOneFormValue B (extractedTheta B h A) i x y w)
        (chartDomain ℝ (Coordinates n) M (frameOpen B i) x) (extChartAt 𝓘ℝ x x) w' =
      fderiv ℝ (fun y ↦ theta (connForm A i x) (h.matrix i ∘ (extChartAt 𝓘ℝ x).symm) y w)
        (extChartAt 𝓘ℝ x x) w' := fun w w' ↦ by
    rw [fderivWithin_of_isOpen (isOpen_chartDomain _ x) hz]
    have h4 : (fun y ↦ chartOneFormValue B (extractedTheta B h A) i x y w) =ᶠ[
        𝓝 (extChartAt 𝓘ℝ x x)]
        fun y ↦ theta (connForm A i x) (h.matrix i ∘ (extChartAt 𝓘ℝ x).symm) y w := by
      filter_upwards [(isOpen_chartDomain _ x).mem_nhds hz] with y hy
      rw [chartOneFormValue, dite_eq_left hy]
      exact extractedTheta_chart h A hy w
    exact congrArg (fun T ↦ T w') (h4.fderiv_eq (𝕜 := ℝ))
  rw [covariantExterior, exteriorOneForm, covExterior]
  simp only [mfderiv_extChartAt_self]
  rw [h1, h1, h2, h2]
  congr 4
  exact congrArg₂ (· - ·) (h3 v u) (h3 u v)

end Bundle

/-! ### Horizontal sections in a chart -/

section Horizontal

/-- A solution of the parallel equation which vanishes at a point vanishes near that point. -/
private lemma eventually_eq_zero_of_parallel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℕ} {D : Set V} (hD : IsOpen D) {a : V → V →L[ℝ] Matrices r} (ha : ContinuousOn a D)
    {g : V → FiberCoordinates r} (hg : ∀ z ∈ D, DifferentiableAt ℝ g z)
    (hg' : ∀ z ∈ D, ∀ w, fderiv ℝ g z w = -(a z w *ᵥ g z)) {z₀ : V} (hz₀ : z₀ ∈ D)
    (h0 : g z₀ = 0) : ∀ᶠ z in 𝓝 z₀, g z = 0 := by
  let μ : Matrices r →L[ℝ] FiberCoordinates r →L[ℝ] FiberCoordinates r :=
    (Matrix.mulVecBilin ℝ ℝ).toContinuousBilinearMap
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hD z₀ hz₀
  filter_upwards [Metric.ball_mem_nhds z₀ hρ] with z hz
  let γ : ℝ → V := fun t ↦ z₀ + t • (z - z₀)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D := fun t ht ↦ hρD
    ((convex_ball z₀ ρ).add_smul_sub_mem (Metric.mem_ball_self hρ) hz ht)
  have hγ' : ∀ t, HasDerivAt γ (z - z₀) t := fun t ↦
    (((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀).congr_deriv (one_smul ℝ _)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (g ∘ γ) (-(μ (a (γ t) (z - z₀)) ((g ∘ γ) t))) t :=
    fun t ht ↦ by
      have h1 := (hg _ (hγ t ht)).hasFDerivAt.comp_hasDerivAt t (hγ' t)
      rwa [hg' _ (hγ t ht)] at h1
  have hcont : ContinuousOn (fun t ↦ μ (a (γ t) (z - z₀))) (Icc 0 1) :=
    μ.continuous.comp_continuousOn ((ha.comp
      (fun t _ ↦ (hγ' t).continuousAt.continuousWithinAt) hγ).clm_apply continuousOn_const)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have h1 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := g ∘ γ) (K := K)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [γ, h0])
    (fun t ht ↦ by
      rw [norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hK t (Ico_subset_Icc_self ht)) (norm_nonneg _)))
    1 ⟨zero_le_one, le_rfl⟩
  simpa [γ] using h1

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] {r k : ℕ} {B : SmoothComplexBundle n M r}
  {A : SmoothConnection B} [SectionCalculus B A.value] {U : Opens M} {i : Fin B.count} {a : M}
  {z : Coordinates n}

local notation "𝓘ℝ" => 𝓘(ℝ, Coordinates n)

private lemma smooth_horizontal (s : horizontalModule B A.value U)
    (hz : z ∈ chartDomain ℝ (Coordinates n) M (U ⊓ frameOpen B i) a) :
    ContDiffAt ℝ ∞ (coordinateSection B i U s.val ∘ (extChartAt 𝓘ℝ a).symm) z := by
  have h1 := smooth_comp_symm ((extChartAt 𝓘ℝ a).map_target hz.1)
    ((s.property.1 i).contMDiffAt ((U.isOpen.inter (B.core.isOpen_baseSet i)).mem_nhds hz.2))
  rwa [(extChartAt 𝓘ℝ a).right_inv hz.1] at h1

private lemma fderiv_horizontal (s : horizontalModule B A.value U)
    (hz : z ∈ chartDomain ℝ (Coordinates n) M (U ⊓ frameOpen B i) a) (w : Coordinates n) :
    fderiv ℝ (coordinateSection B i U s.val ∘ (extChartAt 𝓘ℝ a).symm) z w =
      -(connForm A i a z w *ᵥ coordinateSection B i U s.val ((extChartAt 𝓘ℝ a).symm z)) := by
  have hopen := U.isOpen.inter (B.core.isOpen_baseSet i)
  have h1 := (s.property.1 i).contMDiffAt (hopen.mem_nhds hz.2)
  have h2 := s.property.2 i ⟨_, hz.2.1⟩ hz.2.2 (symmDeriv a z w)
  rw [connectionValue, mfderivWithin_of_isOpen hopen hz.2] at h2
  rw [fderiv_comp_symm hz.1 (h1.mdifferentiableAt (by simp)) w,
    connForm_apply A (i := i) ⟨hz.1, hz.2.2⟩]
  exact eq_neg_of_add_eq_zero_left h2

/-- A horizontal section which vanishes at a point vanishes near that point. -/
private lemma horizontal_eventually_eq_zero (s : horizontalModule B A.value U) {x : M}
    (hx : x ∈ U ⊓ frameOpen B i) (h0 : coordinateSection B i U s.val x = 0) :
    ∀ᶠ y in 𝓝 x, coordinateSection B i U s.val y = 0 := by
  have hsub : chartDomain ℝ (Coordinates n) M (U ⊓ frameOpen B i) x ⊆
      chartDomain ℝ (Coordinates n) M (frameOpen B i) x := fun z hz ↦ ⟨hz.1, hz.2.2⟩
  have h1 := eventually_eq_zero_of_parallel (isOpen_chartDomain (n := n) (U ⊓ frameOpen B i) x)
    (a := chartConnectionMatrix B A.matrix i x) ((A.smooth i x).continuousOn.mono hsub)
    (g := coordinateSection B i U s.val ∘ (extChartAt 𝓘ℝ x).symm)
    (fun z hz ↦ (smooth_horizontal s hz).differentiableAt (by simp))
    (fun z hz w ↦ fderiv_horizontal s hz w) (center_mem_chartDomain hx) (by
      rw [Function.comp_apply, extChartAt_to_inv, h0])
  filter_upwards [(continuousAt_extChartAt (I := 𝓘ℝ) x).eventually h1,
    extChartAt_source_mem_nhds (I := 𝓘ℝ) x] with y hy hys
  rwa [Function.comp_apply, (extChartAt 𝓘ℝ x).left_inv hys] at hy

/-- The matrix whose columns are the coordinates of the sections `s` in the frame `i`. -/
private noncomputable def sectionMatrix (B : SmoothComplexBundle n M r) (i : Fin B.count)
    (U : Opens M) (s : Fin k → RoughSection B U) (x : M) : Matrix (Fin r) (Fin k) ℂ :=
  Matrix.of fun j l ↦ coordinateSection B i U (s l) x j

private lemma smooth_sectionMatrix (s : Fin k → horizontalModule B A.value U)
    (hz : z ∈ chartDomain ℝ (Coordinates n) M (U ⊓ frameOpen B i) a) :
    ContDiffAt ℝ ∞ (sectionMatrix B i U (fun l ↦ (s l).val) ∘ (extChartAt 𝓘ℝ a).symm) z :=
  contDiffAt_matrix_iff.2 fun j l ↦ contDiffAt_pi.1 (smooth_horizontal (s l) hz) j

private lemma fderiv_sectionMatrix (s : Fin k → horizontalModule B A.value U)
    (hz : z ∈ chartDomain ℝ (Coordinates n) M (U ⊓ frameOpen B i) a) (w : Coordinates n) :
    fderiv ℝ (sectionMatrix B i U (fun l ↦ (s l).val) ∘ (extChartAt 𝓘ℝ a).symm) z w =
      -(connForm A i a z w *
        sectionMatrix B i U (fun l ↦ (s l).val) ((extChartAt 𝓘ℝ a).symm z)) := by
  ext j l
  rw [← fderiv_matrix_apply (smooth_sectionMatrix s hz)]
  exact ((contDiffAt_linear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℂ) j)
    (smooth_horizontal (s l) hz)).2 w).trans (congrFun (fderiv_horizontal (s l) hz w) j)

end Horizontal

/-! ### Changes of frame of the bundle -/

section Frames

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  {r : ℕ} {B : SmoothComplexBundle n M r}

private lemma coordinateSection_eq (i : Fin B.count) {U : Opens M} (s : RoughSection B U) {x : M}
    (hx : x ∈ U) : coordinateSection B i U s x =
      B.core.coordChange (B.core.indexAt x) i x (s ⟨x, hx⟩) := by
  rw [coordinateSection, dite_eq_left hx, VectorBundleCore.localTriv_apply]

private lemma transitionMatrix_mulVec_eq (i j : Fin B.count) (x : M) (v : FiberCoordinates r) :
    transitionMatrix B i j x *ᵥ v = B.core.coordChange j i x v :=
  LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℂ (Fin r)) (Pi.basisFun ℂ (Fin r))
    (B.core.coordChange j i x).toLinearMap v

private lemma coordinateSection_change (i j : Fin B.count) {U : Opens M} (s : RoughSection B U)
    {x : M} (hx : x ∈ U) (hi : x ∈ B.core.baseSet i) (hj : x ∈ B.core.baseSet j) :
    coordinateSection B i U s x = transitionMatrix B i j x *ᵥ coordinateSection B j U s x := by
  rw [transitionMatrix_mulVec_eq, coordinateSection_eq i s hx, coordinateSection_eq j s hx,
    B.core.coordChange_comp _ _ _ _ ⟨⟨B.core.mem_baseSet_at x, hj⟩, hi⟩]

private lemma coordChange_injective {i : Fin B.count} {x : M} (hi : x ∈ B.core.baseSet i) :
    Function.Injective (B.core.coordChange (B.core.indexAt x) i x) := fun u v huv ↦ by
  have hx := B.core.mem_baseSet_at x
  have h := congrArg (B.core.coordChange i (B.core.indexAt x) x) huv
  rwa [B.core.coordChange_comp _ _ _ _ ⟨⟨hx, hi⟩, hx⟩,
    B.core.coordChange_comp _ _ _ _ ⟨⟨hx, hi⟩, hx⟩,
    B.core.coordChange_self _ _ hx, B.core.coordChange_self _ _ hx] at h

/-- The metric can be computed in every frame. -/
private lemma metricValue_eq (h : HermitianMetric B) {i : Fin B.count} {x : M}
    (hi : x ∈ B.core.baseSet i) (u v : B.core.Fiber x) :
    metricValue B h x u v = frameMetricValue B h i x (B.core.coordChange (B.core.indexAt x) i x u)
      (B.core.coordChange (B.core.indexAt x) i x v) := by
  have hx := B.core.mem_baseSet_at x
  have h1 : ∀ w : B.core.Fiber x, ((B.core.localTriv (B.core.indexAt x)) ⟨x, w⟩).2 = w :=
    fun w ↦ by
      rw [VectorBundleCore.localTriv_apply]
      exact B.core.coordChange_self _ _ hx _
  have h2 := transitionMatrix_mulVec_eq i (B.core.indexAt x) x u
  have h3 := transitionMatrix_mulVec_eq i (B.core.indexAt x) x v
  rw [metricValue, h1, h1, frameMetricValue, frameMetricValue,
    h.transition i (B.core.indexAt x) x ⟨hi, hx⟩, ← h2, ← h3, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma gram_change (h : HermitianMetric B) {k k' : ℕ} {i i' : Fin B.count} {x : M}
    (hi : x ∈ B.core.baseSet i) (hi' : x ∈ B.core.baseSet i') {S : M → Matrix (Fin r) (Fin k) ℂ}
    {S' : M → Matrix (Fin r) (Fin k') ℂ} {C : Matrix (Fin k) (Fin k') ℂ}
    (hS : S' x = transitionMatrix B i' i x * S x * C) :
    gram (h.matrix i') S' x = Cᴴ * gram (h.matrix i) S x * C := by
  rw [gram, gram, hS, h.transition i' i x ⟨hi', hi⟩]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Frames

/-! ### Local frames of a locally constant subsheaf -/

section Subsheaf

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] {r : ℕ}
  {B : SmoothComplexBundle n M r} {A : SmoothConnection B} [SectionCalculus B A.value]
  {F : CoefficientSheaf (M := M)} (J : F.obj ⟶ horizontalPresheaf B A.value)

/-- Restriction of sections of the sheaf `F`. -/
private noncomputable def restrict (F : CoefficientSheaf (M := M)) {U V : Opens M} (h : V ≤ U) :
    F.obj.obj (op U) →ₗ[ℂ] F.obj.obj (op V) :=
  (F.obj.map (homOfLE h).op).hom

omit [ChartedSpace (Coordinates n) M] in
private lemma restrict_restrict {U V W : Opens M} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (t : F.obj.obj (op U)) : restrict F h₂ (restrict F h₁ t) = restrict F (h₂.trans h₁) t :=
  (congrArg (fun f ↦ f.hom t) (F.obj.map_comp (homOfLE h₁).op (homOfLE h₂).op)).symm

/-- The horizontal section underlying a section of the subsheaf. -/
private noncomputable def toHorizontal (U : Opens M) :
    F.obj.obj (op U) →ₗ[ℂ] horizontalModule B A.value U :=
  (J.app (op U)).hom

private lemma toHorizontal_restrict {U V : Opens M} (h : V ≤ U) (t : F.obj.obj (op U)) (x : V) :
    (toHorizontal J V (restrict F h t)).val x = (toHorizontal J U t).val ⟨x.val, h x.property⟩ :=
  congrArg (fun s : horizontalModule B A.value V ↦ s.val x)
    (congrArg (fun f ↦ f.hom t) (J.naturality (homOfLE h).op))

private lemma coordinateSection_restrict {U V : Opens M} (h : V ≤ U) (t : F.obj.obj (op U))
    (i : Fin B.count) {x : M} (hx : x ∈ V) :
    coordinateSection B i V (toHorizontal J V (restrict F h t)).val x =
      coordinateSection B i U (toHorizontal J U t).val x := by
  rw [coordinateSection_eq _ _ hx, coordinateSection_eq _ _ (h hx), toHorizontal_restrict]

/-- The matrix whose columns are the coordinates in the frame `i` of sections of the subsheaf. -/
private noncomputable def frameMatrix {k : ℕ} (U : Opens M) (i : Fin B.count)
    (s : Fin k → F.obj.obj (op U)) : M → Matrix (Fin r) (Fin k) ℂ :=
  sectionMatrix B i U fun l ↦ (toHorizontal J U (s l)).val

private lemma coordinateSection_sum {k : ℕ} {U V : Opens M} (h : V ≤ U) (c : Fin k → ℂ)
    (s : Fin k → F.obj.obj (op U)) (i : Fin B.count) {x : M} (hx : x ∈ V) :
    coordinateSection B i V (toHorizontal J V (∑ l, c l • restrict F h (s l))).val x =
      frameMatrix J U i s x *ᵥ c := by
  have h1 : (toHorizontal J V (∑ l, c l • restrict F h (s l))).val =
      ∑ l, c l • (toHorizontal J V (restrict F h (s l))).val := by
    simp only [map_sum, map_smul]
    rw [Submodule.coe_sum]
    rfl
  rw [coordinateSection_eq _ _ hx, h1, Finset.sum_apply, map_sum]
  ext j
  simp only [frameMatrix, sectionMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Pi.smul_apply, map_smul, ← coordinateSection_eq _ _ hx, coordinateSection_restrict J h _ _ hx,
    mul_comm]
  rfl

/-- The sections `s` over `U` form a frame of the subsheaf, and `U` lies in the frame `i` of the
bundle: every section of the subsheaf is near each point of `U` a combination of the `s l` with
constant coefficients, and the values of the `s l` at each point of `U` are independent. -/
private structure IsLocalFrame (U : Opens M) (i : Fin B.count) {k : ℕ}
    (s : Fin k → F.obj.obj (op U)) : Prop where
  inFrame : U ≤ frameOpen B i
  span : ∀ (V : Opens M) (t : F.obj.obj (op V)) (y : M), y ∈ V → y ∈ U →
    ∃ (W : Opens M) (_ : y ∈ W) (hV : W ≤ V) (hU : W ≤ U) (c : Fin k → ℂ),
      restrict F hV t = ∑ l, c l • restrict F hU (s l)
  inj : ∀ y ∈ U, Function.Injective (frameMatrix J U i s y).mulVec

/-- A locally constant subsheaf has a local frame around each point. The values of the sections
are independent by uniqueness for the parallel equation. -/
private lemma exists_isLocalFrame [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    (hJ : ∀ U, Function.Injective (toHorizontal J U)) (hF : LocallyConstantFinite F) (x : M) :
    ∃ (U : Opens M) (_ : x ∈ U) (i : Fin B.count) (k : ℕ) (s : Fin k → F.obj.obj (op U)),
      IsLocalFrame J U i s := by
  obtain ⟨U₀, hx, k, e, he⟩ := hF x
  let i := B.core.indexAt x
  let U : Opens M := U₀ ⊓ frameOpen B i
  have hU : U ≤ U₀ := inf_le_left
  let s : Fin k → F.obj.obj (op U) := fun l ↦
    (e U hU).symm (LocallyConstant.const U (Pi.single l 1))
  have hs : ∀ (W : Opens M) (hW : W ≤ U) (c : Fin k → ℂ) (y : W),
      e W (hW.trans hU) (∑ l, c l • restrict F hW (s l)) y = c := fun W hW c y ↦ by
    have h1 : ∀ l, e W (hW.trans hU) (restrict F hW (s l)) y = Pi.single l 1 := fun l ↦ by
      refine (he U W hU (hW.trans hU) hW (s l) y).trans ?_
      simp only [s, LinearEquiv.apply_symm_apply]
      rfl
    have h2 : (∑ l, e W (hW.trans hU) (c l • restrict F hW (s l))) y =
        ∑ l, c l • e W (hW.trans hU) (restrict F hW (s l)) y := by
      rw [← LocallyConstant.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul]; rfl
    rw [map_sum, h2]
    simp only [h1]
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨U, ⟨hx, B.core.mem_baseSet_at x⟩, i, k, s, inf_le_right, fun V t y hyV hyU ↦ ?_,
    fun y hy c c' hc ↦ ?_⟩
  · let V' : Opens M := V ⊓ U
    have hV' : V' ≤ U₀ := inf_le_right.trans hU
    let f := e V' hV' (restrict F inf_le_left t)
    let W : Opens M := ⟨Subtype.val '' {y' : V' | f y' = f ⟨y, hyV, hyU⟩},
      V'.isOpen.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber _)⟩
    have hW : W ≤ V' := by
      rintro _ ⟨y', -, rfl⟩
      exact y'.property
    refine ⟨W, ⟨⟨y, hyV, hyU⟩, rfl, rfl⟩, hW.trans inf_le_left, hW.trans inf_le_right,
      f ⟨y, hyV, hyU⟩, ?_⟩
    apply (e W (hW.trans hV')).injective
    ext1 y'
    rw [hs W (hW.trans inf_le_right), ← restrict_restrict inf_le_left hW]
    refine (he V' W hV' (hW.trans hV') hW _ y').trans ?_
    obtain ⟨_, ⟨y'', hy'', rfl⟩⟩ := y'
    exact hy''
  · let t : F.obj.obj (op U) := ∑ l, (c - c') l • restrict F le_rfl (s l)
    have h1 := horizontal_eventually_eq_zero (i := i) (toHorizontal J U t) ⟨hy, hy.2⟩ (by
      rw [coordinateSection_sum J le_rfl _ _ _ hy, Matrix.mulVec_sub]
      exact sub_eq_zero.2 hc)
    obtain ⟨W', hW', hWo, hyW⟩ := eventually_nhds_iff.1 h1
    let W : Opens M := ⟨W', hWo⟩ ⊓ U
    have hW : W ≤ U := inf_le_right
    have h2 : restrict F hW t = 0 := by
      apply hJ W
      rw [map_zero]
      ext1
      funext y'
      rw [toHorizontal_restrict]
      have h3 := hW' y'.val y'.property.1
      rw [coordinateSection_eq _ _ y'.property.2] at h3
      exact coordChange_injective (i := i) y'.property.2.2 (h3.trans (map_zero _).symm)
    have h3 : ∑ l, (c - c') l • restrict F hW (s l) = 0 := by
      rw [← h2]
      simp only [t, map_sum, map_smul, restrict_restrict]
    have h4 := hs W hW (c - c') ⟨y, hyW, hy⟩
    rw [h3, map_zero] at h4
    exact sub_eq_zero.1 h4.symm

variable {J} {U U' : Opens M} {i i' : Fin B.count} {k k' : ℕ} {s : Fin k → F.obj.obj (op U)}
  {s' : Fin k' → F.obj.obj (op U')} {y : M} (h : HermitianMetric B)

namespace IsLocalFrame

private lemma re_det_pos (D : IsLocalFrame J U i s) (hy : y ∈ U) :
    0 < (gram (h.matrix i) (frameMatrix J U i s) y).det.re :=
  (re_det_gram_pos (h.positive i y (D.inFrame hy)) (D.inj y hy)).1

/-- Two local frames differ by a locally constant change of frame. -/
private lemma compare (D : IsLocalFrame J U i s) (D' : IsLocalFrame J U' i' s') (hy : y ∈ U)
    (hy' : y ∈ U') : ∃ C : Matrix (Fin k) (Fin k') ℂ, ∀ᶠ x in 𝓝 y,
      frameMatrix J U' i' s' x = transitionMatrix B i' i x * frameMatrix J U i s x * C := by
  choose W hyW hV hU c hc using fun m ↦ D.span U' (s' m) y hy' hy
  refine ⟨Matrix.of fun l m ↦ c m l, ?_⟩
  filter_upwards [Filter.eventually_all.2 fun m ↦ (W m).isOpen.mem_nhds (hyW m)] with x hx
  ext j m
  have hx' := hx m
  have h1 : coordinateSection B i' U' (toHorizontal J U' (s' m)).val x =
      transitionMatrix B i' i x *ᵥ (frameMatrix J U i s x *ᵥ c m) := by
    rw [← coordinateSection_restrict J (hV m) (s' m) i' hx', hc m,
      ← coordinateSection_sum J (hU m) (c m) s i hx']
    exact coordinateSection_change i' i _ hx' (D'.inFrame (hV m hx')) (D.inFrame (hU m hx'))
  have h2 := congrFun h1 j
  rw [Matrix.mulVec_mulVec] at h2
  exact h2

private lemma card_le (D : IsLocalFrame J U i s) (D' : IsLocalFrame J U' i' s') (hy : y ∈ U)
    (hy' : y ∈ U') : k' ≤ k := by
  obtain ⟨C, hC⟩ := D.compare D' hy hy'
  have h1 : Function.Injective C.mulVecLin := fun v w hvw ↦ D'.inj y hy' (by
    change C *ᵥ v = C *ᵥ w at hvw
    simp only [hC.self_of_nhds, ← Matrix.mulVec_mulVec, hvw])
  simpa using LinearMap.finrank_le_finrank_of_injective h1

/-- The potentials of two local frames differ by a locally constant function. -/
private lemma logDet_compare (D : IsLocalFrame J U i s) (D' : IsLocalFrame J U' i' s') (hy : y ∈ U)
    (hy' : y ∈ U') : ∃ c : ℝ, logDet (h.matrix i') (frameMatrix J U' i' s') =ᶠ[𝓝 y]
      fun x ↦ logDet (h.matrix i) (frameMatrix J U i s) x + c := by
  obtain rfl : k = k' := le_antisymm (D'.card_le D hy' hy) (D.card_le D' hy hy')
  obtain ⟨C, hC⟩ := D.compare D' hy hy'
  refine ⟨Real.log (Complex.normSq C.det), ?_⟩
  filter_upwards [hC, U.isOpen.mem_nhds hy, U'.isOpen.mem_nhds hy'] with x hx hxU hxU'
  have h1 : (gram (h.matrix i') (frameMatrix J U' i' s') x).det.re =
      (gram (h.matrix i) (frameMatrix J U i s) x).det.re * Complex.normSq C.det := by
    rw [gram_change h (D.inFrame hxU) (D'.inFrame hxU') hx, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_conjTranspose, mul_comm (star C.det), mul_assoc,
      show star C.det * C.det = (Complex.normSq C.det : ℂ) from
        (Complex.normSq_eq_conj_mul_self).symm, Complex.re_mul_ofReal]
  have h2 : Complex.normSq C.det ≠ 0 := fun h0 ↦ by
    have h3 := D'.re_det_pos h hxU'
    rw [h1, h0, mul_zero] at h3
    exact lt_irrefl _ h3
  rw [logDet, logDet, h1, Real.log_mul (D.re_det_pos h hxU).ne' h2]

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

private lemma eventually_horizontalFrameAt (D : IsLocalFrame J U i s) (hy : y ∈ U) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, Coordinates n) y y), HorizontalFrameAt (connForm A i y)
      (h.matrix i ∘ (extChartAt 𝓘(ℝ, Coordinates n) y).symm)
      (frameMatrix J U i s ∘ (extChartAt 𝓘(ℝ, Coordinates n) y).symm) z := by
  filter_upwards [(isOpen_chartDomain (n := n) U y).mem_nhds (center_mem_chartDomain hy)] with z hz
  have hz' : z ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) y := ⟨hz.1, D.inFrame hz.2⟩
  have hz'' : z ∈ chartDomain ℝ (Coordinates n) M (U ⊓ frameOpen B i) y :=
    ⟨hz.1, hz.2, D.inFrame hz.2⟩
  exact ⟨smooth_connForm A hz', smooth_metric h hz',
    smooth_sectionMatrix (fun l ↦ toHorizontal J U (s l)) hz'', h.positive i _ hz'.2,
    fderiv_sectionMatrix (fun l ↦ toHorizontal J U (s l)) hz'', D.inj _ hz.2⟩

private lemma smooth_logDet (D : IsLocalFrame J U i s) (hy : y ∈ U) :
    ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ (logDet (h.matrix i) (frameMatrix J U i s)) y :=
  contMDiffAt_of_chart (D.eventually_horizontalFrameAt h hy).self_of_nhds.smooth_logDet

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]

/-- For a pluriharmonic metric, the potential of a local frame has nonnegative Levi form. Where it
vanishes, the self-adjoint part of the connection preserves the span of the frame. -/
private lemma levi_nonneg (hh : IsPluriharmonic B h A) (D : IsLocalFrame J U i s) (hy : y ∈ U)
    (u : Coordinates n) :
    0 ≤ leviAt (logDet (h.matrix i) (frameMatrix J U i s)) y u ∧
      (leviAt (logDet (h.matrix i) (frameMatrix J U i s)) y u = 0 →
        selfAdj (connForm A i y) (h.matrix i ∘ (extChartAt 𝓘(ℝ, Coordinates n) y).symm)
            (extChartAt 𝓘(ℝ, Coordinates n) y y) u *
          proj (h.matrix i ∘ (extChartAt 𝓘(ℝ, Coordinates n) y).symm)
            (frameMatrix J U i s ∘ (extChartAt 𝓘(ℝ, Coordinates n) y).symm)
            (extChartAt 𝓘(ℝ, Coordinates n) y y) =
        proj (h.matrix i ∘ (extChartAt 𝓘(ℝ, Coordinates n) y).symm)
            (frameMatrix J U i s ∘ (extChartAt 𝓘(ℝ, Coordinates n) y).symm)
            (extChartAt 𝓘(ℝ, Coordinates n) y y) *
          selfAdj (connForm A i y) (h.matrix i ∘ (extChartAt 𝓘(ℝ, Coordinates n) y).symm)
            (extChartAt 𝓘(ℝ, Coordinates n) y y) u *
          proj (h.matrix i ∘ (extChartAt 𝓘(ℝ, Coordinates n) y).symm)
            (frameMatrix J U i s ∘ (extChartAt 𝓘(ℝ, Coordinates n) y).symm)
            (extChartAt 𝓘(ℝ, Coordinates n) y y)) := by
  have hg := D.eventually_horizontalFrameAt h hy
  refine HorizontalFrameAt.levi_logDet hg u
    (HorizontalFrameAt.covDeriv_add_covDeriv_eq_zero hg (connForm_neg A) u ?_)
  have h1 := (hh i y (D.inFrame hy) u (Complex.I • u)).2.1
  rwa [typeOneOne, covariantExterior_center h A (D.inFrame hy),
    covariantExterior_center h A (D.inFrame hy)] at h1

variable [ExteriorTheory ℝ (Coordinates n) M] [CompactSpace M] [T2Space M]

private lemma levi_eq_zero (η : KahlerStructure n M) (hh : IsPluriharmonic B h A)
    (hJ : ∀ U, Function.Injective (toHorizontal J U)) (hF : LocallyConstantFinite F)
    (D : IsLocalFrame J U i s) (hy : y ∈ U) (u : Coordinates n) :
    leviAt (logDet (h.matrix i) (frameMatrix J U i s)) y u = 0 := by
  choose U' hU' i' k' s' D' using exists_isLocalFrame J hJ hF
  have h1 := leviAt_eq_zero η
    (f := fun x ↦ logDet (h.matrix (i' x)) (frameMatrix J (U' x) (i' x) (s' x)))
    ⟨fun x ↦ (D' x).smooth_logDet h (hU' x), fun x ↦ by
      filter_upwards [(U' x).isOpen.mem_nhds (hU' x)] with y hy
      exact (D' x).logDet_compare h (D' y) hy (hU' y)⟩
    (fun x u ↦ ((D' x).levi_nonneg h hh (hU' x) u).1) y u
  obtain ⟨c, hc⟩ := D.logDet_compare h (D' y) hy (hU' y)
  rw [← h1]
  exact (leviAt_congr hc u).symm

/-- Near each point, the orthogonal projection of a horizontal section onto the span of a local
frame has constant coefficients in the frame. -/
private lemma exists_coefficients (η : KahlerStructure n M) (hh : IsPluriharmonic B h A)
    (hJ : ∀ U, Function.Injective (toHorizontal J U)) (hF : LocallyConstantFinite F)
    (D : IsLocalFrame J U i s) {V : Opens M} (t : horizontalModule B A.value V) (hy : y ∈ U)
    (hyV : y ∈ V) : ∃ c : Fin k → ℂ, ∀ᶠ x in 𝓝 y, ((frameMatrix J U i s x)ᴴ * h.matrix i x) *ᵥ
      (coordinateSection B i V t.val x - frameMatrix J U i s x *ᵥ c) = 0 := by
  let τ : M → Matrix (Fin r) (Fin 1) ℂ := sectionMatrix B i V fun _ ↦ t.val
  let c : M → Matrix (Fin k) (Fin 1) ℂ := fun x ↦ (gram (h.matrix i) (frameMatrix J U i s) x)⁻¹ *
    ((frameMatrix J U i s x)ᴴ * h.matrix i x) * τ x
  -- the coefficients are smooth and have derivative zero in the chart at each point
  have hc : ∀ x ∈ U ⊓ V, ContDiffAt ℝ ∞ (c ∘ (extChartAt 𝓘(ℝ, Coordinates n) x).symm)
      (extChartAt 𝓘(ℝ, Coordinates n) x x) ∧
      ∀ w, fderiv ℝ (c ∘ (extChartAt 𝓘(ℝ, Coordinates n) x).symm)
        (extChartAt 𝓘(ℝ, Coordinates n) x x) w = 0 := fun x hx ↦ by
    have h1 := D.eventually_horizontalFrameAt h hx.1
    have h2 := h1.self_of_nhds
    have hz : extChartAt 𝓘(ℝ, Coordinates n) x x ∈
        chartDomain ℝ (Coordinates n) M (V ⊓ frameOpen B i) x :=
      center_mem_chartDomain ⟨hx.2, D.inFrame hx.1⟩
    have h3 := smooth_sectionMatrix (fun _ : Fin 1 ↦ t) hz
    exact ⟨contDiffAt_matrix_mul (contDiffAt_matrix_mul h2.smooth_gram_inv h2.smooth_star_mul) h3,
      fun w ↦ HorizontalFrameAt.fderiv_coefficients h1 h3 w
        (fderiv_sectionMatrix (fun _ : Fin 1 ↦ t) hz w)
        ((D.levi_nonneg h hh hx.1 w).2 (D.levi_eq_zero h η hh hJ hF hx.1 w))⟩
  have : IsManifold 𝓘(ℝ, Coordinates n) 1 M := .of_le (n := ∞) (by simp)
  have hd : ∀ x ∈ U ⊓ V,
      MDifferentiableAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Matrix (Fin k) (Fin 1) ℂ) c x := fun x hx ↦
    (contMDiffAt_of_chart (hc x hx).1).mdifferentiableAt (by simp)
  have hd0 : ∀ x ∈ U ⊓ V,
      mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Matrix (Fin k) (Fin 1) ℂ) c x = 0 := fun x hx ↦ by
    ext1 w
    have h1 := fderiv_comp_symm (f := c) (mem_extChartAt_target (I := 𝓘(ℝ, Coordinates n)) x)
      (by rw [extChartAt_to_inv]; exact hd x hx) w
    rw [(hc x hx).2 w, symmDeriv_center, extChartAt_to_inv] at h1
    exact h1.symm
  have hn : ((U ⊓ V : Opens M) : Set M) ∈ 𝓝 y := (U ⊓ V).isOpen.mem_nhds ⟨hy, hyV⟩
  refine ⟨fun l ↦ c y l 0, ?_⟩
  filter_upwards [eventually_apply_eq_of_eventually_mfderiv_eq_zero
    (Filter.mem_of_superset hn hd) (Filter.mem_of_superset hn hd0), hn] with x hx hxUV
  have h1 : ((frameMatrix J U i s x)ᴴ * h.matrix i x) * frameMatrix J U i s x * c y =
      ((frameMatrix J U i s x)ᴴ * h.matrix i x) * τ x := by
    rw [← hx]
    change gram (h.matrix i) (frameMatrix J U i s) x *
      ((gram (h.matrix i) (frameMatrix J U i s) x)⁻¹ *
        ((frameMatrix J U i s x)ᴴ * h.matrix i x) * τ x) = _
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _
      (isUnit_det_gram (h.positive i x (D.inFrame hxUV.1)) (D.inj x hxUV.1))]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero]
  ext j
  exact (congrFun (congrFun h1 j) 0).symm

end IsLocalFrame

end Subsheaf

/-! ### The orthogonal projection onto the subsheaf -/

section Projection

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] {r : ℕ}
  {B : SmoothComplexBundle n M r} {A : SmoothConnection B} [SectionCalculus B A.value]
  {F : CoefficientSheaf (M := M)} (J : F.obj ⟶ horizontalPresheaf B A.value)
  (h : HermitianMetric B)

/-- The vectors of the fibre at `y` orthogonal to the values at `y` of sections of the subsheaf. -/
private noncomputable def orthogonal (y : M) : Submodule ℂ (B.core.Fiber y) where
  carrier := {v | ∀ (V : Opens M) (hy : y ∈ V) (s : F.obj.obj (op V)),
    metricValue B h y ((toHorizontal J V s).val ⟨y, hy⟩) v = 0}
  zero_mem' V hy s := by
    rw [metricValue_eq h (B.core.mem_baseSet_at y), map_zero, frameMetricValue, Matrix.mulVec_zero,
      dotProduct_zero]
  add_mem' hv hw V hy s := by
    have h1 := hv V hy s
    have h2 := hw V hy s
    rw [metricValue_eq h (B.core.mem_baseSet_at y), frameMetricValue] at h1 h2 ⊢
    rw [map_add, Matrix.mulVec_add, dotProduct_add, h1, h2, add_zero]
  smul_mem' c v hv V hy s := by
    have h1 := hv V hy s
    rw [metricValue_eq h (B.core.mem_baseSet_at y), frameMetricValue] at h1 ⊢
    rw [map_smul, Matrix.mulVec_smul, dotProduct_smul, h1, smul_zero]

/-- The section `t'` of the subsheaf is the orthogonal projection of the horizontal section `t`. -/
private def IsProj {V : Opens M} (t : horizontalModule B A.value V) (t' : F.obj.obj (op V)) :
    Prop :=
  ∀ y : V, t.val y - (toHorizontal J V t').val y ∈ orthogonal J h y.val

variable {J h} {V : Opens M}

private lemma IsProj.unique (hJ : ∀ U, Function.Injective (toHorizontal J U))
    {t : horizontalModule B A.value V} {t₁ t₂ : F.obj.obj (op V)} (h₁ : IsProj J h t t₁)
    (h₂ : IsProj J h t t₂) : t₁ = t₂ := by
  refine sub_eq_zero.1 (hJ V ?_)
  rw [map_zero]
  ext1
  funext y
  have hx := B.core.mem_baseSet_at y.val
  have h3 : (toHorizontal J V (t₁ - t₂)).val y =
      (t.val y - (toHorizontal J V t₂).val y) - (t.val y - (toHorizontal J V t₁).val y) := by
    rw [map_sub, sub_sub_sub_cancel_left]
    rfl
  have h4 : (toHorizontal J V (t₁ - t₂)).val y ∈ orthogonal J h y.val :=
    h3 ▸ Submodule.sub_mem _ (h₂ y) (h₁ y)
  have h5 := h4 V y.property (t₁ - t₂)
  rw [metricValue_eq h hx] at h5
  by_contra hne
  exact (frameMetricValue_positive B h _ _ hx _ fun h0 ↦
    hne (coordChange_injective hx (h0.trans (map_zero _).symm))).ne' h5

private lemma IsProj.restrict {W : Opens M} (hW : W ≤ V) {t : horizontalModule B A.value V}
    {t' : F.obj.obj (op V)} (ht : IsProj J h t t') :
    IsProj J h (horizontalRestriction B A.value hW t)
      (PluriharmonicSemisimplicity.restrict F hW t') := fun y ↦ by
  rw [toHorizontal_restrict]
  exact ht ⟨y.val, hW y.property⟩

private lemma IsProj.add {t₁ t₂ : horizontalModule B A.value V} {t₁' t₂' : F.obj.obj (op V)}
    (h₁ : IsProj J h t₁ t₁') (h₂ : IsProj J h t₂ t₂') : IsProj J h (t₁ + t₂) (t₁' + t₂') :=
  fun y ↦ by
    have h3 : (t₁ + t₂).val y - (toHorizontal J V (t₁' + t₂')).val y =
        (t₁.val y - (toHorizontal J V t₁').val y) + (t₂.val y - (toHorizontal J V t₂').val y) := by
      rw [map_add]
      exact add_sub_add_comm _ _ _ _
    rw [h3]
    exact Submodule.add_mem _ (h₁ y) (h₂ y)

private lemma IsProj.smul {t : horizontalModule B A.value V} {t' : F.obj.obj (op V)}
    (ht : IsProj J h t t') (c : ℂ) : IsProj J h (c • t) (c • t') := fun y ↦ by
  have h1 : (c • t).val y - (toHorizontal J V (c • t')).val y =
      c • (t.val y - (toHorizontal J V t').val y) := by
    rw [map_smul]
    exact (smul_sub c _ _).symm
  rw [h1]
  exact Submodule.smul_mem _ c (ht y)

private lemma isProj_self (t : F.obj.obj (op V)) : IsProj J h (toHorizontal J V t) t := fun y ↦ by
  rw [sub_self]
  exact Submodule.zero_mem _

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M] [CompactSpace M] [T2Space M]

private lemma exists_isProj_near (η : KahlerStructure n M) (hh : IsPluriharmonic B h A)
    (hJ : ∀ U, Function.Injective (toHorizontal J U)) (hF : LocallyConstantFinite F)
    (t : horizontalModule B A.value V) (y : V) :
    ∃ (W : Opens M) (_ : y.val ∈ W) (hW : W ≤ V) (t' : F.obj.obj (op W)),
      IsProj J h (horizontalRestriction B A.value hW t) t' := by
  obtain ⟨U, hyU, i, k, s, D⟩ := exists_isLocalFrame J hJ hF y.val
  obtain ⟨c, hc⟩ := D.exists_coefficients h η hh hJ hF t hyU y.property
  obtain ⟨W', hW', hWo, hyW⟩ := eventually_nhds_iff.1 hc
  let W : Opens M := ⟨W', hWo⟩ ⊓ (U ⊓ V)
  have hWU : W ≤ U := inf_le_right.trans inf_le_left
  have hWV : W ≤ V := inf_le_right.trans inf_le_right
  refine ⟨W, ⟨hyW, hyU, y.property⟩, hWV, ∑ l, c l • restrict F hWU (s l), fun x V' hx s' ↦ ?_⟩
  have hi : x.val ∈ B.core.baseSet i := D.inFrame (hWU x.property)
  obtain ⟨W₁, hxW₁, hW₁V, hW₁U, d, hd⟩ := D.span V' s' x.val hx (hWU x.property)
  -- the coordinates in the frame `i` of the two vectors
  have h1 : B.core.coordChange (B.core.indexAt x.val) i x.val
      ((toHorizontal J V' s').val ⟨x.val, hx⟩) = frameMatrix J U i s x.val *ᵥ d := by
    rw [← coordinateSection_eq i _ hx, ← coordinateSection_restrict J hW₁V s' i hxW₁, hd,
      coordinateSection_sum J hW₁U d s i hxW₁]
  have h2 : B.core.coordChange (B.core.indexAt x.val) i x.val
      ((horizontalRestriction B A.value hWV t).val x -
        (toHorizontal J W (∑ l, c l • restrict F hWU (s l))).val x) =
      coordinateSection B i V t.val x.val - frameMatrix J U i s x.val *ᵥ c := by
    rw [map_sub, coordinateSection_eq i _ (hWV x.property),
      ← coordinateSection_sum J hWU c s i x.property, coordinateSection_eq i _ x.property]
    rfl
  rw [metricValue_eq h hi, h1, h2, frameMetricValue, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hW' x.val x.property.1, dotProduct_zero]

private lemma exists_isProj (η : KahlerStructure n M) (hh : IsPluriharmonic B h A)
    (hJ : ∀ U, Function.Injective (toHorizontal J U)) (hF : LocallyConstantFinite F)
    (t : horizontalModule B A.value V) : ∃ t' : F.obj.obj (op V), IsProj J h t t' := by
  choose W hyW hW t' ht' using exists_isProj_near η hh hJ hF t
  let F' : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M) := F
  obtain ⟨g, hg, -⟩ := F'.existsUnique_gluing' (fun y : V ↦ W y) V (fun y ↦ homOfLE (hW y))
    (fun y hy ↦ Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyW ⟨y, hy⟩⟩) t' (fun y z ↦
      IsProj.unique hJ ((ht' y).restrict inf_le_left) ((ht' z).restrict inf_le_right))
  refine ⟨g, fun x ↦ ?_⟩
  have h1 := ht' x ⟨x.val, hyW x⟩
  rw [← hg x] at h1
  have h2 := toHorizontal_restrict J (hW x) g ⟨x.val, hyW x⟩
  change t.val x - (toHorizontal J (W x) (restrict F (hW x) g)).val ⟨x.val, hyW x⟩ ∈ _ at h1
  rwa [h2] at h1

/-- For a pluriharmonic metric on a compact Kähler manifold, orthogonal projection is a retraction
of the presheaf of horizontal sections onto a locally constant subsheaf. The connection need not
be flat. -/
private lemma exists_retraction (η : KahlerStructure n M) (hh : IsPluriharmonic B h A)
    (hJ : ∀ U, Function.Injective (toHorizontal J U)) (hF : LocallyConstantFinite F) :
    ∃ q : horizontalPresheaf B A.value ⟶ F.obj, J ≫ q = 𝟙 F.obj := by
  choose q hq using fun (V : Opens M) (t : horizontalModule B A.value V) ↦
    exists_isProj (h := h) η hh hJ hF t
  let Q : ∀ V : Opens M, horizontalModule B A.value V →ₗ[ℂ] F.obj.obj (op V) := fun V ↦
    { toFun := q V
      map_add' := fun t₁ t₂ ↦ IsProj.unique hJ (hq V _) ((hq V t₁).add (hq V t₂))
      map_smul' := fun c t ↦ IsProj.unique hJ (hq V _) ((hq V t).smul c) }
  refine ⟨{ app := fun V ↦ ModuleCat.ofHom (Q V.unop), naturality := fun V W f ↦ ?_ }, ?_⟩
  · ext t
    exact IsProj.unique hJ (hq W.unop _) ((hq V.unop t).restrict f.unop.le)
  · ext V t
    exact IsProj.unique hJ (hq V.unop _) (isProj_self t)

end Projection

/-! ### The sheaf condition for horizontal sections -/

section Sheaf

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] {r : ℕ}

/-- Compatible horizontal sections glue uniquely. -/
private lemma isSheaf_horizontal (B : SmoothComplexBundle n M r) (A : OneFormValue B)
    [SectionCalculus B A] :
    Presheaf.IsSheaf (Opens.grothendieckTopology M) (horizontalPresheaf B A) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat ℂ))]
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types (X := TopCat.of M) _
    fun ι U sf hsf ↦ ?_
  change ∀ i, horizontalModule B A (U i) at sf
  have hU : ∀ i, U i ≤ iSup U := le_iSup U
  choose c hc using fun x : (iSup U : Opens M) ↦ Opens.mem_iSup.1 x.property
  let s : RoughSection B (iSup U) := fun x ↦ (sf (c x)).val ⟨x.val, hc x⟩
  have hr : ∀ i, restrictSection B (hU i) s = (sf i).val := fun i ↦ funext fun x ↦
    congrArg (fun t : horizontalModule B A (U (c ⟨x.val, hU i x.property⟩) ⊓ U i) ↦
      t.val ⟨x.val, hc _, x.property⟩) (hsf (c ⟨x.val, hU i x.property⟩) i)
  have hs : IsSmoothSection B (iSup U) s := fun j x hx ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx.1
    refine ((((sf i).property.1 j).contMDiffAt (((U i).isOpen.inter
      (B.core.isOpen_baseSet j)).mem_nhds ⟨hi, hx.2⟩)).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(U i).isOpen.mem_nhds hi] with y hy
    rw [coordinateSection_eq j s (hU i hy), coordinateSection_eq j _ hy, ← hr i]
    rfl
  refine ⟨⟨s, hs, fun j x hx u ↦ ?_⟩, fun i ↦ Subtype.ext (hr i), fun t ht ↦
    Subtype.ext (funext fun x ↦ ?_)⟩
  · have h1 := SectionCalculus.restriction (A := A) j _ (U (c x)) (hU _) s hs ⟨x.val, hc x⟩ hx u
    rw [hr] at h1
    exact h1.symm.trans ((sf (c x)).property.2 j ⟨x.val, hc x⟩ hx u)
  · exact congrArg (fun t : horizontalModule B A (U (c x)) ↦ t.val ⟨x.val, hc x⟩) (ht (c x))

end Sheaf

end MathlibExt.AlgebraicGeometry.PluriharmonicSemisimplicity

open MathlibExt.AlgebraicGeometry.PluriharmonicSemisimplicity

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M]

-- The proof does not use that `A` is flat, nor that `M` is connected, nonempty or second-countable.
-- These hypotheses are part of the stated setting; flatness makes the horizontal sections a local
-- system.
/-- Part of the nonabelian Hodge correspondence: let $M$ be a compact, connected, nonempty,
Hausdorff, second-countable complex manifold modelled on $\mathbb{C}^n$ (smooth as a real
manifold) with a Kähler form $\eta$, and let $A$ be a flat connection on a smooth complex vector
bundle $B$ on $M$ that is pluriharmonic for a Hermitian metric $h$ (`IsPluriharmonic`). Then the
local system of horizontal sections of $A$ is semisimple: every locally constant subsheaf of
finite rank of its sheaf of horizontal sections has a retraction. We assume the local calculus,
gluing and sheafification properties of the functions, sections and forms on $M$ used to define
these objects. -/
public theorem pluriharmonic_flat_horizontals_semisimple [CompactSpace M] [T2Space M]
    [_hsc : SecondCountableTopology M] [_hcon : ConnectedSpace M] [_hne : Nonempty M]
    (eta : KahlerStructure n M) {r : ℕ} (B : SmoothComplexBundle n M r) (h : HermitianMetric B)
    (A : SmoothConnection B) [SectionCalculus B A.value]
    [HasSheafify (Opens.grothendieckTopology M) (ModuleCat.{0} ℂ)] (_hflat : IsFlat B A)
    (hh : IsPluriharmonic B h A) : SemisimpleHorizontals B A := by
  intro F hF ι hι
  have : IsIso (toSheafify (Opens.grothendieckTopology M) (horizontalPresheaf B A.value)) :=
    isIso_toSheafify _ (isSheaf_horizontal B A.value)
  let σ := toSheafify (Opens.grothendieckTopology M) (horizontalPresheaf B A.value)
  let J : F.obj ⟶ horizontalPresheaf B A.value := ι.hom ≫ inv σ
  have hι' : Mono ι.hom := inferInstance
  have hJ : ∀ U, Function.Injective (toHorizontal J U) := fun U ↦ by
    have h1 : Mono J := inferInstance
    exact (ModuleCat.mono_iff_injective (J.app (op U))).1 inferInstance
  obtain ⟨q, hq⟩ := exists_retraction eta hh hJ hF
  refine ⟨⟨inv σ ≫ q⟩, ?_⟩
  ext1
  exact (Category.assoc ι.hom (inv σ) q).symm.trans hq
