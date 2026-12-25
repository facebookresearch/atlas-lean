/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
public import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Bar and Higgs components of a reconstructed connection

In the original frames the metric derivative is Hermitian, so the Chern
term is the unitary part and has type (1,0). This lets us recognize
sections in the bar kernel by their holomorphic coordinates.
-/

namespace MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces

open KahlerClassGeometry SmoothHarmonicBundleGeometry
open HarmonicHorizontalSheaves HarmonicHolomorphicModuleModels
open HarmonicHolomorphicSectionKernels HolomorphicCoefficientSheaves ManifoldDifferentialForms
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology ComplexOrder

set_option backward.isDefEq.respectTransparency false

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
variable (B : SmoothComplexBundle n M r) (h : HermitianMetric B)

private lemma hermitian_differential (i : Fin B.count) (x : M) (hx : x ∈ B.core.baseSet i)
    (u : Coordinates n) : (matrixDifferential B i (h.matrix i) x u)ᴴ =
      matrixDifferential B i (h.matrix i) x u := by
  have hN := (B.core.isOpen_baseSet i).mem_nhds hx
  let J : Matrices r →L[ℝ] Matrices r := (starL' ℝ).toContinuousLinearMap
  have he : J ∘ h.matrix i =ᶠ[𝓝 x] h.matrix i :=
    Filter.eventuallyEq_of_mem hN fun y hy ↦ (h.positive i y hy).isHermitian
  have hd := ((h.smooth i).contMDiffAt hN).mdifferentiableAt (by simp)
  have hd' := J.hasMFDerivAt.comp x hd.hasMFDerivAt
  have hs := (hd'.congr_of_eventuallyEq he.symm).mfderiv
  unfold matrixDifferential
  rw [mfderivWithin_of_mem_nhds hN]
  exact (DFunLike.congr_fun hs u).symm

private lemma complex_derivative (U : TopologicalSpace.Opens M) (x : M) (hx : x ∈ U)
    (f : M → FiberCoordinates r)
    (hf : ∀ j, IsHolomorphic (Coordinates n) M (fun y : U ↦ f y.val j)) (u : Coordinates n) :
    (show FiberCoordinates r from mfderivWithin 𝓘(ℝ, Coordinates n) 𝓘(ℝ, FiberCoordinates r)
      f U x (Complex.I • u)) =
      Complex.I • (show FiberCoordinates r from mfderivWithin 𝓘(ℝ, Coordinates n)
        𝓘(ℝ, FiberCoordinates r) f U x u) := by
  let e := extChartAt 𝓘(ℂ, Coordinates n) x
  have hn : chartDomain ℂ (Coordinates n) M U x ∈ 𝓝 (e x) := by
    refine Filter.inter_mem (extChartAt_target_mem_nhds x) ?_
    apply (continuousAt_extChartAt_symm'' (mem_extChartAt_target x)).preimage_mem_nhds
    apply U.isOpen.mem_nhds
    rw [(extChartAt 𝓘(ℂ, Coordinates n) x).left_inv (mem_extChartAt_source x)]
    exact hx
  have hd : DifferentiableAt ℂ (f ∘ e.symm) (e x) := by
    apply differentiableAt_pi.mpr
    intro j
    refine (((hf j x).contDiffAt hn).differentiableAt (by simp)).congr_of_eventuallyEq ?_
    refine Filter.eventuallyEq_of_mem hn fun z hz ↦ ?_
    rw [chartFunction, dite_eq_left hz]
    rfl
  have dr := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [mfderivWithin_of_mem_nhds (U.isOpen.mem_nhds hx), mfderiv]
  split
  · change (fderivWithin ℝ (f ∘ e.symm) (Set.range (id : Coordinates n → Coordinates n))
      (e x)) (Complex.I • u) = Complex.I •
        (fderivWithin ℝ (f ∘ e.symm) (Set.range (id : Coordinates n → Coordinates n)) (e x)) u
    rw [Set.range_id, fderivWithin_univ, dr]
    exact map_smul (fderiv ℂ (f ∘ e.symm) (e x)) Complex.I u
  · change (0 : FiberCoordinates r) = Complex.I • (0 : FiberCoordinates r)
    rw [smul_zero]

variable (F : HolomorphicHiggsField B)
  (C : ConnectionRealization B (reconstructedConnection B h F.value))

private lemma connection_parts (i : Fin B.count) (x : M) (hx : x ∈ B.core.baseSet i)
    (u : Coordinates n) :
    unitaryPart B h C.connection i x u = chernConnectionValue B h i x u ∧
    selfAdjointPart B h C.connection i x u =
      F.theta i x u + thetaAdjoint B h F.value i x u := by
  let G := h.matrix i x
  let X := matrixDifferential B i (h.matrix i) x u
  let Y := matrixDifferential B i (h.matrix i) x (Complex.I • u)
  let T := F.theta i x u
  let J := fun Z : Matrices r ↦ G⁻¹ * Zᴴ * G
  let P := G⁻¹ * ((1 / 2 : ℂ) • (X - Complex.I • Y))
  have hG : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (h.positive i x hx).isUnit
  have hg : Gᴴ = G := (h.positive i x hx).isHermitian
  have hJ : J (J T) = T := by
    unfold J
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_conjTranspose, hg, Matrix.nonsing_inv_mul_cancel_left G _ hG,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.mul_one]
  have hP : J P = G⁻¹ * ((1 / 2 : ℂ) • (X + Complex.I • Y)) := by
    have hx' : Xᴴ = X := hermitian_differential B h i x hx u
    have hy' : Yᴴ = Y := hermitian_differential B h i x hx (Complex.I • u)
    unfold J P
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hg, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.mul_one]
    simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hx', hy']
  have hadd (Z Z' : Matrices r) : J (Z + Z') = J Z + J Z' := by
    simp only [J, Matrix.conjTranspose_add, mul_add, add_mul]
  have hc : C.connection.matrix i x u = P + T + J T :=
    congrArg (fun A : OneFormValue B ↦ A i x u) C.normalized
  have ha : adjointConnection B h C.connection i x u = P - (T + J T) := by
    change G⁻¹ * X - J (C.connection.matrix i x u) = _
    rw [hc, hadd, hadd, hJ, hP]
    simp only [P, Matrix.mul_smul, mul_add, mul_sub]
    module
  unfold unitaryPart SmoothHarmonicBundleGeometry.selfAdjointPart
  rw [hc, ha]
  change (1 / 2 : ℂ) • (P + T + J T + (P - (T + J T))) = P ∧
    (1 / 2 : ℂ) • (P + T + J T - (P - (T + J T))) = T + J T
  constructor <;> module

/-- For a Hermitian metric `h` and a connection `C` realizing reconstruction from the holomorphic
Higgs field `F`, the extracted bar matrix vanishes and the extracted Higgs matrix is that of `F`
at every point `x` of frame `i` and every coordinate vector `u`. -/
public theorem reconstruction_components (i : Fin B.count) (x : M) (hx : x ∈ B.core.baseSet i)
    (u : Coordinates n) :
    extractedBarConnection B h C.connection i x u = 0 ∧
    extractedTheta B h C.connection i x u = F.theta i x u := by
  have hC : chernConnectionValue B h i x (Complex.I • u) =
      Complex.I • chernConnectionValue B h i x u := by
    have hneg : matrixDifferential B i (h.matrix i) x (-u) =
        -matrixDifferential B i (h.matrix i) x u := by
      unfold matrixDifferential
      exact map_neg _ u
    simp only [chernConnectionValue, typeOneZero]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, hneg, ← Matrix.mul_smul]
    rw [smul_neg, sub_neg_eq_add, smul_comm Complex.I (1 / 2 : ℂ), smul_sub,
      smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  have hT : thetaAdjoint B h F.value i x (Complex.I • u) =
      (-Complex.I) • thetaAdjoint B h F.value i x u := by
    simp [thetaAdjoint, HolomorphicHiggsField.value, Matrix.conjTranspose_smul]
  obtain ⟨hp, hq⟩ := connection_parts B h F C i x hx u
  obtain ⟨hp', hq'⟩ := connection_parts B h F C i x hx (Complex.I • u)
  unfold extractedBarConnection typeZeroOne extractedTheta typeOneZero
  rw [hp, hp', hq, hq', hC, hT, map_smul]
  simp only [smul_add, smul_smul, Complex.I_mul_I, mul_neg, neg_neg, one_smul, neg_one_smul]
  constructor <;> module

/-- For a connection `C` realizing reconstruction from `h` and `F`, a smooth section `s` over `U`
lies in the bar kernel if each coordinate is holomorphic on the overlap with its frame. -/
public theorem barHolomorphic_of_coordinates (U : TopologicalSpace.Opens M) (s : RoughSection B U)
    (hs : IsSmoothSection B U s)
    (hf : ∀ (i : Fin B.count) (j : Fin r), IsHolomorphic (Coordinates n) M
      (fun y : ↥(U ⊓ frameOpen B i) ↦ coordinateSection B i U s y.val j)) :
    IsBarHolomorphic B h C.connection U s := by
  refine ⟨hs, ?_⟩
  intro i x hx u
  rw [barConnectionValue_formula, (reconstruction_components B h F C i x.val hx u).1,
    Matrix.zero_mulVec, add_zero]
  have he := complex_derivative (U ⊓ frameOpen B i) x.val ⟨x.property, hx⟩
    (coordinateSection B i U s) (hf i) u
  erw [he, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

end MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
