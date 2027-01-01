/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Sheaves.LocalPredicate
import MathlibExt.AlgebraicGeometry.SmoothBundleLocalCoordinates
import MathlibExt.Analysis.ODE.FlatConnection
import MathlibExt.Geometry.Manifold.MFDeriv.VanishingDerivative

/-!
# Horizontal sections of a flat connection are locally constant

For a smooth connection with vanishing curvature on a smooth complex vector bundle, the sheaf of
horizontal sections is locally constant of finite rank: every point has an open neighbourhood over
whose open subsets the sections of this sheaf are identified, complex-linearly and compatibly with
restriction, with the locally constant functions to `ℂ^k` for some `k`.

## Main result

* `native_flat_horizontal_locally_constant`
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TopologicalSpace Set
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open scoped Manifold ContDiff Matrix Topology Matrix.Norms.Elementwise

/-- The antisymmetrized derivative of a one-form commutes with pullback along a `C²` map. -/
private theorem fderiv_pullback_sub_swap {E E' A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {α : E → E →L[ℝ] A} {β : E' → E' →L[ℝ] A} {ψ : E → E'} {y : E}
    (hβ : DifferentiableAt ℝ β (ψ y)) (hψ : ContDiffAt ℝ 2 ψ y)
    (h : α =ᶠ[𝓝 y] fun x ↦ (β (ψ x)).comp (fderiv ℝ ψ x)) (u v : E) :
    fderiv ℝ α y u v - fderiv ℝ α y v u =
      fderiv ℝ β (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) -
        fderiv ℝ β (ψ y) (fderiv ℝ ψ y v) (fderiv ℝ ψ y u) := by
  have h1 : HasFDerivAt (β ∘ ψ) ((fderiv ℝ β (ψ y)).comp (fderiv ℝ ψ y)) y :=
    HasFDerivAt.comp (g := β) y hβ.hasFDerivAt (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) y) y :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h3 : fderiv ℝ (fderiv ℝ ψ) y u v = fderiv ℝ (fderiv ℝ ψ) y v u :=
    (hψ.isSymmSndFDerivAt (by simp)).eq u v
  rw [((h1.clm_comp h2).congr_of_eventuallyEq h).fderiv]
  simp [h3]

variable {M : Type} [TopologicalSpace M]

section Auxiliary

variable {n : ℕ} [ChartedSpace (Coordinates n) M]

local notation "𝓘ℝ" => 𝓘(ℝ, Coordinates n)

/-- The product rule for a continuous bilinear map of functions on a manifold. -/
private theorem hasMFDerivAt_bilinear {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : M → F₁} {g : M → F₂} {y : M}
    {f' : Coordinates n →L[ℝ] F₁} {g' : Coordinates n →L[ℝ] F₂}
    (hf : HasMFDerivAt 𝓘ℝ 𝓘(ℝ, F₁) f y f') (hg : HasMFDerivAt 𝓘ℝ 𝓘(ℝ, F₂) g y g') :
    HasMFDerivAt 𝓘ℝ 𝓘(ℝ, F₃) (fun x ↦ μ (f x) (g x)) y
      ((μ.flip (g y)).comp f' + (μ (f y)).comp g') := by
  refine ⟨(μ.continuous.continuousAt.comp hf.1).clm_apply hg.1, ?_⟩
  refine (μ.hasFDerivWithinAt_of_bilinear hf.2 hg.2).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ ?_)
  have hf0 : writtenInExtChartAt 𝓘ℝ 𝓘(ℝ, F₁) y f (extChartAt 𝓘ℝ y y) = f y := by simp
  have hg0 : writtenInExtChartAt 𝓘ℝ 𝓘(ℝ, F₂) y g (extChartAt 𝓘ℝ y y) = g y := by simp
  rw [hf0, hg0]
  exact add_comm _ _

/-- Matrix multiplication as a continuous real bilinear map. -/
private noncomputable def matrixMul (r : ℕ) : Matrices r →L[ℝ] Matrices r →L[ℝ] Matrices r :=
  (LinearMap.mul ℝ (Matrices r)).toContinuousBilinearMap

/-- Matrix-vector multiplication as a continuous real bilinear map. -/
@[expose] public noncomputable def matrixMulVec (r : ℕ) :
    Matrices r →L[ℝ] FiberCoordinates r →L[ℝ] FiberCoordinates r :=
  (Matrix.mulVecBilin ℝ ℝ).toContinuousBilinearMap

variable {r : ℕ} (B : SmoothComplexBundle n M r)

/-! ### The curvature in a fixed chart -/

/-- The curvature `Dα(u)(v) - Dα(v)(u) + α(u) α(v) - α(v) α(u)` of a matrix-valued one-form. -/
private noncomputable def formCurvature (α : Coordinates n → Coordinates n →L[ℝ] Matrices r)
    (z u v : Coordinates n) : Matrices r :=
  fderiv ℝ α z u v - fderiv ℝ α z v u + (α z u * α z v - α z v * α z u)

/-- The part of a real chart over a frame of a smooth complex bundle is open
by `ContinuousOn.isOpen_inter_preimage` applied to the inverse chart. -/
public theorem isOpen_frameChartDomain (i : Fin B.count) (a : M) :
    IsOpen (chartDomain ℝ (Coordinates n) M (frameOpen B i) a) :=
  (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a)
    (frameOpen B i).isOpen

private theorem center_mem_frameChartDomain {i : Fin B.count} {x : M} (hx : x ∈ B.core.baseSet i) :
    extChartAt 𝓘ℝ x x ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) x := by
  refine ⟨mem_extChartAt_target x, ?_⟩
  rw [mem_preimage, extChartAt_to_inv]
  exact hx

/-- The matrix of a smooth connection in a chart is differentiable over the reals
at every chart point lying over the chosen frame domain. -/
public theorem differentiableAt_chartConnectionMatrix (A : SmoothConnection B) (i : Fin B.count)
    (a : M) {z : Coordinates n} (hz : z ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) a) :
    DifferentiableAt ℝ (chartConnectionMatrix B A.matrix i a) z :=
  ((A.smooth i a).contDiffAt ((isOpen_frameChartDomain B i a).mem_nhds hz)).differentiableAt
    (by simp)

section RealManifold

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

private theorem contDiffAt_coordChange (a x : M) {z : Coordinates n}
    (hz : z ∈ (extChartAt 𝓘ℝ a).target)
    (hx : (extChartAt 𝓘ℝ a).symm z ∈ (extChartAt 𝓘ℝ x).source) :
    ContDiffAt ℝ ∞ (extChartAt 𝓘ℝ x ∘ (extChartAt 𝓘ℝ a).symm) z := by
  have h := contDiffWithinAt_ext_coord_change (I := 𝓘ℝ) (n := ∞) x a (y := z) ⟨hz, hx⟩
  rwa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h

/-- The chain rule for the inverse charts at `a` and `x`. -/
private theorem mfderiv_extChartAt_symm_eq_comp (a x : M) {z : Coordinates n}
    (hz : z ∈ (extChartAt 𝓘ℝ a).target)
    (hx : (extChartAt 𝓘ℝ a).symm z ∈ (extChartAt 𝓘ℝ x).source) :
    (show Coordinates n →L[ℝ] Coordinates n from mfderiv 𝓘ℝ 𝓘ℝ (extChartAt 𝓘ℝ a).symm z) =
      (show Coordinates n →L[ℝ] Coordinates n from mfderiv 𝓘ℝ 𝓘ℝ (extChartAt 𝓘ℝ x).symm
        ((extChartAt 𝓘ℝ x) ((extChartAt 𝓘ℝ a).symm z))).comp
        (fderiv ℝ (extChartAt 𝓘ℝ x ∘ (extChartAt 𝓘ℝ a).symm) z) := by
  have : IsManifold 𝓘ℝ 1 M := .of_le (n := ∞) (by simp)
  set ψ := extChartAt 𝓘ℝ x ∘ (extChartAt 𝓘ℝ a).symm
  have h1 : HasMFDerivAt 𝓘ℝ 𝓘ℝ ψ z (fderiv ℝ ψ z) :=
    ((contDiffAt_coordChange a x hz hx).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have h2 : MDifferentiableAt 𝓘ℝ 𝓘ℝ (extChartAt 𝓘ℝ x).symm (ψ z) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘ℝ) (x := x)
      ((extChartAt 𝓘ℝ x).map_source hx)
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have h3 : (extChartAt 𝓘ℝ a).symm =ᶠ[𝓝 z] (extChartAt 𝓘ℝ x).symm ∘ ψ := by
    filter_upwards [(continuousAt_extChartAt_symm'' hz).preimage_mem_nhds
      ((isOpen_extChartAt_source x).mem_nhds hx)] with w hw
    exact ((extChartAt 𝓘ℝ x).left_inv hw).symm
  exact ((h2.hasMFDerivAt.comp z h1).congr_of_eventuallyEq h3).mfderiv

/-- Near a point `y` of the chart at `a`, the connection form read in that chart is the pullback of
the one read in the chart at the point of `M` over `y`. -/
private theorem chartConnectionMatrix_eventuallyEq
    (P : Fin B.count → M → Coordinates n →L[ℝ] Matrices r) (i : Fin B.count) (a : M)
    {y : Coordinates n} (hy : y ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) a) :
    chartConnectionMatrix B P i a =ᶠ[𝓝 y] fun z ↦
      (chartConnectionMatrix B P i ((extChartAt 𝓘ℝ a).symm y)
        ((extChartAt 𝓘ℝ ((extChartAt 𝓘ℝ a).symm y) ∘ (extChartAt 𝓘ℝ a).symm) z)).comp
      (fderiv ℝ (extChartAt 𝓘ℝ ((extChartAt 𝓘ℝ a).symm y) ∘ (extChartAt 𝓘ℝ a).symm) z) := by
  classical
  set x := (extChartAt 𝓘ℝ a).symm y
  filter_upwards [(isOpen_frameChartDomain B i a).mem_nhds hy,
    (continuousAt_extChartAt_symm'' hy.1).preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘ℝ) x).mem_nhds (mem_extChartAt_source x))] with z hz hzx
  have h1 := (extChartAt 𝓘ℝ x).left_inv hzx
  have h2 : (extChartAt 𝓘ℝ x ∘ (extChartAt 𝓘ℝ a).symm) z ∈
      chartDomain ℝ (Coordinates n) M (frameOpen B i) x := by
    refine ⟨(extChartAt 𝓘ℝ x).map_source hzx, ?_⟩
    rw [mem_preimage, Function.comp_apply, h1]
    exact hz.2
  rw [chartConnectionMatrix, dite_eq_left hz, chartConnectionMatrix, dite_eq_left h2]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have h3 := congrArg (fun L ↦ L u) (mfderiv_extChartAt_symm_eq_comp a x hz.1 hzx)
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at h3 ⊢
  rw [h1]
  exact congrArg (P i _) h3

/-- The curvature of a flat connection vanishes at the centre of the chart at `x`, for the
connection form read in that chart. -/
private theorem formCurvature_center (A : SmoothConnection B) (hA : IsFlat B A) (i : Fin B.count)
    {x : M} (hx : x ∈ B.core.baseSet i) (u v : Coordinates n) :
    formCurvature (chartConnectionMatrix B A.matrix i x) (extChartAt 𝓘ℝ x x) u v = 0 := by
  classical
  have : IsManifold 𝓘ℝ 1 M := .of_le (n := ∞) (by simp)
  have hz := center_mem_frameChartDomain B hx
  have h1 : ∀ v u, fderivWithin ℝ (fun y ↦ chartOneFormValue B A.value i x y v)
      (chartDomain ℝ (Coordinates n) M (frameOpen B i) x) (extChartAt 𝓘ℝ x x) u =
      fderiv ℝ (chartConnectionMatrix B A.matrix i x) (extChartAt 𝓘ℝ x x) u v := by
    intro v u
    have h : (fun y ↦ chartOneFormValue B A.value i x y v) =
        fun y ↦ chartConnectionMatrix B A.matrix i x y v := by
      funext y
      unfold chartOneFormValue chartConnectionMatrix
      split_ifs <;> rfl
    rw [fderivWithin_of_isOpen (isOpen_frameChartDomain B i x) hz, h,
      ((differentiableAt_chartConnectionMatrix B A i x hz).hasFDerivAt.clm_apply
        (hasFDerivAt_const v _)).fderiv]
    simp
  have h2 : ∀ u, SmoothConnection.value B A i x u =
      chartConnectionMatrix B A.matrix i x (extChartAt 𝓘ℝ x x) u := by
    intro u
    have h := mfderivWithin_range_extChartAt_symm (I := 𝓘ℝ) (x := x)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    rw [chartConnectionMatrix, dite_eq_left hz, h, extChartAt_to_inv]
    rfl
  have h3 := hA i x hx u v
  simp only [curvatureValue, exteriorOneForm, h1, h2] at h3
  rw [mfderiv_extChartAt_self] at h3
  rw [formCurvature, ← add_sub_assoc]
  exact h3

/-- The curvature of a flat connection vanishes at every point of a fixed chart, for the connection
form read in that chart. -/
private theorem formCurvature_chart (A : SmoothConnection B) (hA : IsFlat B A) (i : Fin B.count)
    (a : M) {y : Coordinates n} (hy : y ∈ chartDomain ℝ (Coordinates n) M (frameOpen B i) a)
    (u v : Coordinates n) :
    formCurvature (chartConnectionMatrix B A.matrix i a) y u v = 0 := by
  have h1 := chartConnectionMatrix_eventuallyEq B A.matrix i a hy
  set x := (extChartAt 𝓘ℝ a).symm y
  set ψ := extChartAt 𝓘ℝ x ∘ (extChartAt 𝓘ℝ a).symm
  rw [formCurvature, fderiv_pullback_sub_swap (ψ := ψ) (β := chartConnectionMatrix B A.matrix i x)
    (differentiableAt_chartConnectionMatrix B A i x (center_mem_frameChartDomain B hy.2))
    ((contDiffAt_coordChange a x hy.1 (mem_extChartAt_source x)).of_le (by simp)) h1 u v,
    h1.eq_of_nhds]
  exact formCurvature_center B A hA i hy.2 _ _

end RealManifold

/-! ### Parallel frames -/

/-- A smooth solution `H` over `U` of the parallel equation of a connection in the frame `i`,
with a smooth left inverse `K` and the equation satisfied by `K`. -/
private structure ParallelFrame (A : SmoothConnection B) (i : Fin B.count) (U : Opens M) where
  inFrame : U ≤ frameOpen B i
  H : M → Matrices r
  K : M → Matrices r
  smooth_H : ContMDiffOn 𝓘ℝ 𝓘(ℝ, Matrices r) ∞ H U
  smooth_K : ContMDiffOn 𝓘ℝ 𝓘(ℝ, Matrices r) ∞ K U
  mul_eq_one : ∀ y ∈ U, K y * H y = 1
  parallel_H : ∀ y ∈ U, ∀ u : Coordinates n,
    (show Matrices r from mfderiv 𝓘ℝ 𝓘(ℝ, Matrices r) H y u) = -(A.matrix i y u * H y)
  parallel_K : ∀ y ∈ U, ∀ u : Coordinates n,
    (show Matrices r from mfderiv 𝓘ℝ 𝓘(ℝ, Matrices r) K y u) = K y * A.matrix i y u

variable {B}

/-- The restriction of a parallel frame to a smaller open set. -/
private def ParallelFrame.mono {A : SmoothConnection B} {i : Fin B.count} {U V : Opens M}
    (F : ParallelFrame B A i U) (h : V ≤ U) : ParallelFrame B A i V where
  inFrame := h.trans F.inFrame
  H := F.H
  K := F.K
  smooth_H := F.smooth_H.mono h
  smooth_K := F.smooth_K.mono h
  mul_eq_one y hy := F.mul_eq_one y (h hy)
  parallel_H y hy := F.parallel_H y (h hy)
  parallel_K y hy := F.parallel_K y (h hy)

variable (B)

/-- A flat connection has a parallel frame around each point. -/
private theorem exists_parallelFrame [IsManifold 𝓘ℝ ∞ M] (A : SmoothConnection B)
    (hA : IsFlat B A) (x₀ : M) :
    ∃ U : Opens M, x₀ ∈ U ∧ ∃ i, Nonempty (ParallelFrame B A i U) := by
  have : IsManifold 𝓘ℝ 1 M := .of_le (n := ∞) (by simp)
  let i := B.core.indexAt x₀
  let φ := extChartAt 𝓘ℝ x₀
  obtain ⟨ρ, hρ, hρD, G, K, hG, hK, hKG, hG', hK'⟩ :=
    FlatConnection.exists_ball_parallel_frame (matrixMul r) mul_assoc (mul_one 1) (n := ⊤) le_top
      (isOpen_frameChartDomain B i x₀) (A.smooth i x₀)
      (fun y hy ↦ formCurvature_chart B A hA i x₀ hy)
      (center_mem_frameChartDomain B (B.core.mem_baseSet_at x₀))
  let U : Opens M := ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) ρ,
    isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball⟩
  -- At a point of `U`, the connection form is read off in the chart at `x₀`.
  have hα : ∀ y ∈ U, ∀ u : Coordinates n, chartConnectionMatrix B A.matrix i x₀ (φ y)
      (show Coordinates n from mfderiv 𝓘ℝ 𝓘ℝ φ y u) = A.matrix i y u := fun y hy u ↦ by
    classical
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘ℝ) (x := x₀) hy.1
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    rw [chartConnectionMatrix, dite_eq_left (hρD hy.2), ContinuousLinearMap.comp_apply]
    exact congrArg₂ (fun (z : M) (v : Coordinates n) ↦ A.matrix i z v) (φ.left_inv hy.1)
      (congrArg (fun L ↦ L u) h)
  have hφ : ∀ y ∈ U, y ∈ (chartAt (Coordinates n) x₀).source := fun y hy ↦ by
    simpa [φ] using hy.1
  have hpull : ∀ F : Coordinates n → Matrices r, ContDiffOn ℝ ∞ F (Metric.ball (φ x₀) ρ) →
      ContMDiffOn 𝓘ℝ 𝓘(ℝ, Matrices r) ∞ (F ∘ φ) U ∧
      ∀ y ∈ U, ∀ u, (show Matrices r from mfderiv 𝓘ℝ 𝓘(ℝ, Matrices r) (F ∘ φ) y u) =
        fderiv ℝ F (φ y) (show Coordinates n from mfderiv 𝓘ℝ 𝓘ℝ φ y u) := fun F hF ↦ by
    refine ⟨hF.contMDiffOn.comp (contMDiffOn_extChartAt.mono hφ) fun y hy ↦ hy.2, fun y hy u ↦ ?_⟩
    rw [(((hF.contDiffAt (Metric.isOpen_ball.mem_nhds hy.2)).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt.comp y
        (mdifferentiableAt_extChartAt (hφ y hy)).hasMFDerivAt).mfderiv]
    rfl
  exact ⟨U, ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hρ⟩, i, ⟨{
    inFrame := fun y hy ↦ by
      have h := (hρD hy.2).2
      rw [mem_preimage, φ.left_inv hy.1] at h
      exact h
    H := G ∘ φ
    K := K ∘ φ
    smooth_H := (hpull G hG).1
    smooth_K := (hpull K hK).1
    mul_eq_one := fun y hy ↦ hKG _ hy.2
    parallel_H := fun y hy u ↦ by
      rw [(hpull G hG).2 y hy u, hG' _ hy.2, hα y hy u]
      rfl
    parallel_K := fun y hy u ↦ by
      rw [(hpull K hK).2 y hy u, hK' _ hy.2, hα y hy u]
      rfl }⟩⟩

/-! ### Changes of frame -/

/-- Multiplying a fibre vector by the transition matrix from frame `j` to frame `i`
gives the bundle's coordinate change from `j` to `i` at the same point. -/
public theorem transitionMatrix_mulVec (i j : Fin B.count) (x : M) (v : FiberCoordinates r) :
    transitionMatrix B i j x *ᵥ v = B.core.coordChange j i x v := by
  rw [transitionMatrix, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_mulVec]
  rfl

private theorem transitionMatrix_mul (i j : Fin B.count) {x : M} (hi : x ∈ B.core.baseSet i)
    (hj : x ∈ B.core.baseSet j) : transitionMatrix B i j x * transitionMatrix B j i x = 1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, transitionMatrix_mulVec,
    Matrix.one_mulVec]
  rw [B.core.coordChange_comp i j i x ⟨⟨hi, hj⟩, hi⟩, B.core.coordChange_self i x hi]

/-- The transition matrix from frame `j` to frame `i` of a smooth complex
bundle is smooth over the reals on the intersection of their domains. -/
public theorem contMDiffOn_transitionMatrix (i j : Fin B.count) :
    ContMDiffOn 𝓘ℝ 𝓘(ℝ, Matrices r) ∞ (transitionMatrix B i j)
      (B.core.baseSet i ∩ B.core.baseSet j) := by
  let b := Pi.basisFun ℂ (Fin r)
  let Λ : (FiberCoordinates r →L[ℂ] FiberCoordinates r) →ₗ[ℝ] Matrices r :=
    { toFun := fun T ↦ LinearMap.toMatrix b b T.toLinearMap
      map_add' := fun S T ↦ map_add (LinearMap.toMatrix b b) _ _
      map_smul' := fun c T ↦ by
        ext
        simp [b] }
  have : FiniteDimensional ℝ (FiberCoordinates r →L[ℂ] FiberCoordinates r) :=
    FiniteDimensional.trans ℝ ℂ _
  have h := B.smooth j i
  rw [inter_comm] at h
  exact Λ.toContinuousLinearMap.contMDiff.comp_contMDiffOn h

private theorem coordinateSection_apply (i : Fin B.count) (V : Opens M) (s : RoughSection B V)
    (x : V) : coordinateSection B i V s x = B.core.coordChange (B.core.indexAt x) i x (s x) := by
  classical
  simp only [coordinateSection, dite_eq_left x.property, VectorBundleCore.localTriv_apply]

private theorem mdifferentiableAt_coordinateSection {i : Fin B.count} {V : Opens M}
    {s : RoughSection B V} (hs : IsSmoothSection B V s) {x : M} (hx : x ∈ V)
    (hi : x ∈ B.core.baseSet i) :
    MDifferentiableAt 𝓘ℝ 𝓘(ℝ, FiberCoordinates r) (coordinateSection B i V s) x :=
  ((hs i).contMDiffAt ((V.isOpen.inter (B.core.isOpen_baseSet i)).mem_nhds
    ⟨hx, hi⟩)).mdifferentiableAt (by simp)

/-- On an overlap of two frames, the connection values of a smooth section correspond under the
transition matrix. -/
private theorem connectionValue_eq_mulVec (A : SmoothConnection B) (i j : Fin B.count)
    {V : Opens M} {s : RoughSection B V} (hs : IsSmoothSection B V s) (x : V)
    (hi : x.val ∈ B.core.baseSet i) (hj : x.val ∈ B.core.baseSet j) (u : Coordinates n) :
    connectionValue B A.value i V s x u =
      transitionMatrix B i j x *ᵥ connectionValue B A.value j V s x u := by
  have hopen := (B.core.isOpen_baseSet i).inter (B.core.isOpen_baseSet j)
  have h1 : ∀ y ∈ (V : Set M) ∩ (B.core.baseSet i ∩ B.core.baseSet j), coordinateSection B i V s y =
      matrixMulVec r (transitionMatrix B i j y) (coordinateSection B j V s y) := fun y hy ↦ by
    change _ = transitionMatrix B i j y *ᵥ _
    rw [transitionMatrix_mulVec, coordinateSection_apply B i V s ⟨y, hy.1⟩,
      coordinateSection_apply B j V s ⟨y, hy.1⟩,
      B.core.coordChange_comp _ _ _ _ ⟨⟨B.core.mem_baseSet_at y, hy.2.2⟩, hy.2.1⟩]
  have h2 := (hasMFDerivAt_bilinear (matrixMulVec r)
    (((contMDiffOn_transitionMatrix B i j).contMDiffAt (hopen.mem_nhds
      ⟨hi, hj⟩)).mdifferentiableAt (by simp)).hasMFDerivAt
    (mdifferentiableAt_coordinateSection B hs x.property hj).hasMFDerivAt).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem ((V.isOpen.inter hopen).mem_nhds ⟨x.property, hi, hj⟩) h1)
  have h3 := A.transition i j x.val ⟨hi, hj⟩ u
  rw [mfderivWithin_of_isOpen hopen ⟨hi, hj⟩] at h3
  unfold connectionValue
  rw [mfderivWithin_of_isOpen (V.isOpen.inter (B.core.isOpen_baseSet i)) ⟨x.property, hi⟩,
    mfderivWithin_of_isOpen (V.isOpen.inter (B.core.isOpen_baseSet j)) ⟨x.property, hj⟩,
    h2.mfderiv, h1 x ⟨x.property, hi, hj⟩]
  let T := transitionMatrix B i j x
  let dT : Matrices r := mfderiv 𝓘ℝ 𝓘(ℝ, Matrices r) (transitionMatrix B i j) x.val u
  let ds : FiberCoordinates r :=
    mfderiv 𝓘ℝ 𝓘(ℝ, FiberCoordinates r) (coordinateSection B j V s) x.val u
  let v := coordinateSection B j V s x
  have h4 : T * A.matrix j x u = A.matrix i x u * T + dT := by
    have hT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv _
      (Matrix.isUnit_det_of_right_inverse (transitionMatrix_mul B i j hi hj))
    rw [h3]
    change T * (T⁻¹ * A.matrix i x u * T + T⁻¹ * dT) = _
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hT, one_mul, one_mul]
  change dT *ᵥ v + T *ᵥ ds + A.matrix i x u *ᵥ T *ᵥ v = T *ᵥ (ds + A.matrix j x u *ᵥ v)
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h4, Matrix.add_mulVec]
  abel

/-! ### Horizontal sections over a neighbourhood with a parallel frame -/

section ParallelFrame

variable {B} {A : SmoothConnection B} [SectionCalculus B A.value] {i : Fin B.count} {V : Opens M}

/-- The coordinates of a horizontal section in a parallel frame are locally constant. -/
private theorem ParallelFrame.isLocallyConstant [IsManifold 𝓘ℝ ∞ M] (F : ParallelFrame B A i V)
    (s : horizontalModule B A.value V) :
    IsLocallyConstant fun y : V ↦ F.K y *ᵥ coordinateSection B i V s.val y := by
  have : IsManifold 𝓘ℝ 1 M := .of_le (n := ∞) (by simp)
  have h0 : ∀ y ∈ V, HasMFDerivAt 𝓘ℝ 𝓘(ℝ, FiberCoordinates r)
      (fun y ↦ matrixMulVec r (F.K y) (coordinateSection B i V s.val y)) y 0 := by
    intro y hy
    refine (hasMFDerivAt_bilinear (matrixMulVec r)
      ((F.smooth_K.contMDiffAt (V.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
      (mdifferentiableAt_coordinateSection B s.property.1 hy
        (F.inFrame hy)).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    have h1 := s.property.2 i ⟨y, hy⟩ (F.inFrame hy) u
    unfold connectionValue at h1
    rw [mfderivWithin_of_isOpen (V.isOpen.inter (B.core.isOpen_baseSet i))
      ⟨hy, F.inFrame hy⟩] at h1
    let dK : Matrices r := mfderiv 𝓘ℝ 𝓘(ℝ, Matrices r) F.K y u
    let ds : FiberCoordinates r :=
      mfderiv 𝓘ℝ 𝓘(ℝ, FiberCoordinates r) (coordinateSection B i V s.val) y u
    let v := coordinateSection B i V s.val y
    have h2 : dK = F.K y * A.matrix i y u := F.parallel_K y hy u
    change ds + A.matrix i y u *ᵥ v = 0 at h1
    change dK *ᵥ v + F.K y *ᵥ ds = 0
    rw [h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, add_comm, h1, Matrix.mulVec_zero]
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  have hx := V.isOpen.mem_nhds x.property
  exact continuous_subtype_val.continuousAt.eventually
    (eventually_apply_eq_of_eventually_mfderiv_eq_zero
      (Filter.mem_of_superset hx fun y hy ↦ (h0 y hy).mdifferentiableAt)
      (Filter.mem_of_superset hx fun y hy ↦ (h0 y hy).mfderiv))

/-- Locally constant coordinates in a parallel frame define a horizontal section. -/
private theorem ParallelFrame.mem_horizontalModule (F : ParallelFrame B A i V)
    (c : LocallyConstant V (FiberCoordinates r)) :
    (fun y : V ↦ B.core.coordChange i (B.core.indexAt y) y (F.H y *ᵥ c y) : RoughSection B V) ∈
      horizontalModule B A.value V := by
  classical
  -- `c'` extends `c` by zero, and `f j` represents the section in the frame `j`.
  let c' : M → FiberCoordinates r := fun y ↦ if hy : y ∈ V then c ⟨y, hy⟩ else 0
  have hcc : ∀ y (hy : y ∈ V), c' y = c ⟨y, hy⟩ := fun y hy ↦ dite_eq_left hy
  have hc' : ∀ y ∈ V, c' =ᶠ[𝓝 y] fun _ ↦ c' y := by
    intro y hy
    rw [Filter.EventuallyEq, ← V.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, hy⟩,
      Filter.eventually_map]
    filter_upwards [c.isLocallyConstant.eventually_eq ⟨y, hy⟩] with z hz
    exact (hcc z z.property).trans (hz.trans (hcc y hy).symm)
  have hHc : ContMDiffOn 𝓘ℝ 𝓘(ℝ, FiberCoordinates r) ∞
      (fun y ↦ matrixMulVec r (F.H y) (c' y)) V :=
    ((matrixMulVec r).contMDiff.comp_contMDiffOn F.smooth_H).clm_apply fun y hy ↦
      (contMDiffAt_const.congr_of_eventuallyEq (hc' y hy)).contMDiffWithinAt
  set s : RoughSection B V := fun y ↦ B.core.coordChange i (B.core.indexAt y) y (F.H y *ᵥ c y)
  let f : Fin B.count → M → FiberCoordinates r := fun j x ↦
    matrixMulVec r (transitionMatrix B j i x) (matrixMulVec r (F.H x) (c' x))
  have hf : ∀ j (x : V), x.val ∈ B.core.baseSet j →
      f j x.val = ((B.core.localTriv j) ⟨x.val, s x⟩).2 := fun j x hj ↦ by
    change transitionMatrix B j i x *ᵥ F.H x *ᵥ c' x = _
    rw [hcc x x.property, transitionMatrix_mulVec, VectorBundleCore.localTriv_apply]
    exact (B.core.coordChange_comp _ _ _ _
      ⟨⟨F.inFrame x.property, B.core.mem_baseSet_at x.val⟩, hj⟩ _).symm
  have hs : IsSmoothSection B V s := (isSmoothSection_iff_of_localTriv B V s f hf).2 fun j ↦ by
    have hsub : (V : Set M) ∩ B.core.baseSet j ⊆ B.core.baseSet j ∩ B.core.baseSet i :=
      fun x hx ↦ ⟨hx.2, F.inFrame hx.1⟩
    exact ((matrixMulVec r).contMDiff.comp_contMDiffOn
      ((contMDiffOn_transitionMatrix B j i).mono hsub)).clm_apply (hHc.mono inter_subset_left)
  refine ⟨hs, fun j x hj u ↦ ?_⟩
  have h1 : ∀ y : V, y.val ∈ B.core.baseSet i →
      matrixMulVec r (F.H y) (c' y) = ((B.core.localTriv i) ⟨y.val, s y⟩).2 := fun y hy ↦ by
    rw [← hf i y hy]
    change _ = transitionMatrix B i i y *ᵥ _
    rw [transitionMatrix_mulVec, B.core.coordChange_self i y hy]
  have h2 := hasMFDerivAt_bilinear (matrixMulVec r)
    ((F.smooth_H.contMDiffAt (V.isOpen.mem_nhds x.property)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    ((hasMFDerivAt_const (c' x.val) x.val).congr_of_eventuallyEq (hc' x.val x.property))
  have h3 : connectionValue B A.value i V s x u = 0 := by
    rw [connectionValue_eq_of_localTriv B A.value i V s (fun y ↦ matrixMulVec r (F.H y) (c' y)) h1
      x (F.inFrame x.property) u, h2.mfderiv]
    let dH : Matrices r := mfderiv 𝓘ℝ 𝓘(ℝ, Matrices r) F.H x.val u
    have h4 : dH = -(A.matrix i x u * F.H x) := F.parallel_H x.val x.property u
    change (dH *ᵥ c' x + F.H x *ᵥ 0) + A.matrix i x u *ᵥ F.H x *ᵥ c' x = 0
    rw [h4, Matrix.mulVec_zero, add_zero, Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]
  rw [connectionValue_eq_mulVec B A j i hs x hj (F.inFrame x.property) u, h3, Matrix.mulVec_zero]

/-- The linear map sending a horizontal section to its coordinates in a parallel frame. -/
private noncomputable def ParallelFrame.coordinates [IsManifold 𝓘ℝ ∞ M]
    (F : ParallelFrame B A i V) :
    horizontalModule B A.value V →ₗ[ℂ] LocallyConstant V (FiberCoordinates r) where
  toFun s := ⟨fun y ↦ F.K y *ᵥ coordinateSection B i V s.val y, F.isLocallyConstant s⟩
  map_add' s t := by
    refine LocallyConstant.ext fun y ↦ ?_
    change F.K y *ᵥ coordinateSection B i V (s.val + t.val) y = F.K y *ᵥ _ + F.K y *ᵥ _
    rw [← Matrix.mulVec_add, coordinateSection_apply, coordinateSection_apply,
      coordinateSection_apply, ← map_add]
    rfl
  map_smul' c s := by
    refine LocallyConstant.ext fun y ↦ ?_
    change F.K y *ᵥ coordinateSection B i V (c • s.val) y = c • F.K y *ᵥ _
    rw [← Matrix.mulVec_smul, coordinateSection_apply, coordinateSection_apply, ← map_smul]
    rfl

private theorem ParallelFrame.bijective_coordinates [IsManifold 𝓘ℝ ∞ M]
    (F : ParallelFrame B A i V) : Function.Bijective F.coordinates := by
  refine ⟨fun s t hst ↦ Subtype.ext (funext fun y ↦ ?_), fun c ↦
    ⟨⟨_, F.mem_horizontalModule c⟩, LocallyConstant.ext fun y ↦ ?_⟩⟩
  · have h1 : F.K y *ᵥ coordinateSection B i V s.val y =
        F.K y *ᵥ coordinateSection B i V t.val y := congrArg (fun c ↦ c y) hst
    have h2 := congrArg (F.H y *ᵥ ·) h1
    simp only [Matrix.mulVec_mulVec, mul_eq_one_comm.mp (F.mul_eq_one y y.property),
      Matrix.one_mulVec, coordinateSection_apply] at h2
    have hy := B.core.mem_baseSet_at y.val
    have h3 := congrArg (B.core.coordChange i (B.core.indexAt y) y) h2
    rwa [B.core.coordChange_comp _ _ _ _ ⟨⟨hy, F.inFrame y.property⟩, hy⟩,
      B.core.coordChange_comp _ _ _ _ ⟨⟨hy, F.inFrame y.property⟩, hy⟩,
      B.core.coordChange_self _ _ hy, B.core.coordChange_self _ _ hy] at h3
  · have hy : y.val ∈ B.core.baseSet i := F.inFrame y.property
    change F.K y *ᵥ coordinateSection B i V _ y = c y
    rw [coordinateSection_apply,
      B.core.coordChange_comp _ _ _ _ ⟨⟨hy, B.core.mem_baseSet_at y.val⟩, hy⟩,
      B.core.coordChange_self _ _ hy, Matrix.mulVec_mulVec, F.mul_eq_one y y.property,
      Matrix.one_mulVec]

end ParallelFrame

/-! ### The sheaf condition -/

/-- Being a horizontal section is a local condition. -/
private def horizontalLocalPredicate (A : OneFormValue B) [SectionCalculus B A] :
    TopCat.LocalPredicate (X := TopCat.of M) (fun x ↦ B.core.Fiber x) where
  pred {U} s := s ∈ horizontalModule B A U
  res {U V} a s hs := (horizontalRestriction B A a.le ⟨s, hs⟩).property
  locality {U} s hs := by
    have hloc : ∀ x ∈ U, ∃ (V : Opens M) (_ : x ∈ V) (a : V ≤ U),
        restrictSection B a s ∈ horizontalModule B A V := fun x hx ↦ by
      obtain ⟨V, hxV, a, hV⟩ := hs ⟨x, hx⟩
      exact ⟨V, hxV, a.le, hV⟩
    have hsmooth : IsSmoothSection B U s := fun i x hx ↦ by
      obtain ⟨V, hxV, a, hV⟩ := hloc x hx.1
      refine (((hV.1 i).contMDiffAt ((V.isOpen.inter (B.core.isOpen_baseSet i)).mem_nhds
        ⟨hxV, hx.2⟩)).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [V.isOpen.mem_nhds hxV] with y hy
      exact (coordinateSection_apply B i U s ⟨y, a hy⟩).trans
        (coordinateSection_apply B i V (restrictSection B a s) ⟨y, hy⟩).symm
    refine ⟨hsmooth, fun i x hx u ↦ ?_⟩
    obtain ⟨V, hxV, a, hV⟩ := hloc x x.property
    rw [← hV.2 i ⟨x, hxV⟩ hx u, SectionCalculus.restriction i U V a s hsmooth ⟨x, hxV⟩ hx u]

/-- The presheaf of horizontal sections is a sheaf. -/
private theorem isSheaf_horizontalPresheaf (A : OneFormValue B) [SectionCalculus B A] :
    Presheaf.IsSheaf (Opens.grothendieckTopology M) (horizontalPresheaf B A) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat ℂ))]
  exact TopCat.subpresheafToTypes.isSheaf (horizontalLocalPredicate B A)

end Auxiliary

-- The proof does not use `[IsManifold 𝓘(ℂ, Coordinates n) ∞ M]`, which the wanted statement keeps.
/-- Actual flat horizontal sections form the same finite locally constant coefficient sheaf. -/
public theorem native_flat_horizontal_locally_constant (n : ℕ) [ChartedSpace (Coordinates n) M]
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    (r : ℕ) (B : SmoothComplexBundle n M r) (A : SmoothConnection B)
    [SectionCalculus B A.value] [HasSheafify (Opens.grothendieckTopology M) (ModuleCat.{0} ℂ)]
    (hA : IsFlat B A) : LocallyConstantFinite (horizontalSheaf B A.value) := by
  intro x₀
  obtain ⟨U, hx₀, i, ⟨F⟩⟩ := exists_parallelFrame B A hA x₀
  have : IsIso (toSheafify (Opens.grothendieckTopology M) (horizontalPresheaf B A.value)) :=
    isIso_toSheafify _ (isSheaf_horizontalPresheaf B A.value)
  let σ : ∀ V : Opens M, horizontalModule B A.value V ≃ₗ[ℂ]
      (horizontalSheaf B A.value).obj.obj (op V) := fun V ↦
    (asIso ((toSheafify (Opens.grothendieckTopology M)
      (horizontalPresheaf B A.value)).app (op V))).toLinearEquiv
  refine ⟨U, hx₀, r, fun V hV ↦ (σ V).symm.trans
    (LinearEquiv.ofBijective _ (F.mono hV).bijective_coordinates), fun V W hV hW h s y ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (σ V).surjective s
  have hσ : ((horizontalSheaf B A.value).obj.map (homOfLE h).op).hom (σ V t) =
      σ W (horizontalRestriction B A.value h t) :=
    (congrArg (fun g ↦ g.hom t) ((toSheafify (Opens.grothendieckTopology M)
      (horizontalPresheaf B A.value)).naturality (homOfLE h).op)).symm
  rw [hσ]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.ofBijective_apply]
  exact congrArg (F.K y *ᵥ ·) ((coordinateSection_apply B i W _ y).trans
    (coordinateSection_apply B i V t.val ⟨y.val, h y.property⟩).symm)
