/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Sites.LeftExact
import MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeSmoothBundleSectionCalculus
import MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondencePluriharmonicFlatHorizontalsSemisimple

/-!
# Tests for semisimplicity of flat bundles with a pluriharmonic metric

The theorem is applied to the trivial bundle of any rank with the zero connection and the standard
metric, over an arbitrary compact Kähler manifold. Over a point every hypothesis is discharged, so
the hypotheses can hold together. This is also the edge case of dimension zero, where every form of
positive degree is zero.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open scoped ComplexOrder ContDiff Manifold Matrix Matrix.Norms.Elementwise

namespace MathlibExtTest.AlgebraicGeometry.KahlerHiggsCorrespondencePluriharmonicFlatHorizontalsSemisimple

noncomputable section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] {r : ℕ}

variable (n M r) in
/-- The trivial bundle of rank `r`. -/
private abbrev trivialBundle : SmoothComplexBundle n M r where
  count := 1
  core := trivialVectorBundleCore ℂ M (FiberCoordinates r) (Fin 1)
  smooth _ _ := contMDiffOn_const

private theorem transitionMatrix_trivial (i j : Fin (trivialBundle n M r).count) :
    transitionMatrix (trivialBundle n M r) i j = fun _ ↦ 1 := by
  funext x
  exact LinearMap.toMatrix_id _

/-- The connection `d` on the trivial bundle. -/
private def zeroConnection : SmoothConnection (trivialBundle n M r) where
  matrix _ _ := 0
  smooth i a := by
    have h : chartConnectionMatrix (trivialBundle n M r) (fun _ _ ↦ 0) i a = fun _ ↦ 0 := by
      funext z
      unfold chartConnectionMatrix
      split_ifs <;> rfl
    rw [h]
    exact contDiffOn_const
  transition i j x _ u := by
    rw [transitionMatrix_trivial, mfderivWithin_const]
    simp

/-- The metric for which the standard frame is orthonormal. -/
private def standardMetric : HermitianMetric (trivialBundle n M r) where
  matrix _ _ := 1
  smooth _ := contMDiffOn_const
  positive _ _ _ := Matrix.PosDef.one
  transition i j x _ := by simp [transitionMatrix_trivial]

private theorem exteriorOneForm_zero (i : Fin (trivialBundle n M r).count) (x : M)
    (u v : Coordinates n) : exteriorOneForm (trivialBundle n M r) 0 i x u v = 0 := by
  have h : ∀ w, (fun y ↦ chartOneFormValue (trivialBundle n M r) 0 i x y w) = fun _ ↦ 0 :=
    fun w ↦ by
      funext y
      unfold chartOneFormValue
      split_ifs <;> rfl
  simp [exteriorOneForm, h]

private theorem isFlat_zeroConnection : IsFlat (trivialBundle n M r) zeroConnection := by
  intro i x _ u v
  change curvatureValue (trivialBundle n M r) 0 i x u v = 0
  simp [curvatureValue, exteriorOneForm_zero]

private theorem isPluriharmonic_standardMetric :
    IsPluriharmonic (trivialBundle n M r) standardMetric zeroConnection := by
  have h1 : adjointConnection (trivialBundle n M r) standardMetric zeroConnection = 0 := by
    funext i x u
    have h2 : matrixDifferential (trivialBundle n M r) i (standardMetric.matrix i) x u = 0 := by
      change (mfderivWithin 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Matrices r) (fun _ : M ↦ (1 : Matrices r))
        ((trivialBundle n M r).core.baseSet i) x) u = 0
      rw [mfderivWithin_const]
      rfl
    rw [adjointConnection, h2]
    change _ - _ * (0 : Matrices r)ᴴ * _ = 0
    simp
  have h2 : unitaryPart (trivialBundle n M r) standardMetric zeroConnection = 0 := by
    funext i x u
    rw [unitaryPart, h1]
    change (1 / 2 : ℂ) • ((0 : Matrices r) + 0) = 0
    simp
  have h3 : extractedTheta (trivialBundle n M r) standardMetric zeroConnection = 0 := by
    have h4 : MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry.selfAdjointPart
        (trivialBundle n M r) standardMetric zeroConnection = 0 := by
      funext i x u
      rw [MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry.selfAdjointPart, h1]
      change (1 / 2 : ℂ) • ((0 : Matrices r) - 0) = 0
      simp
    funext i x u
    simp [extractedTheta, h4, typeOneZero]
  intro i x _ u v
  rw [h2, h3]
  simp [typeZeroTwo, typeOneOne, curvatureValue, covariantExterior, exteriorOneForm_zero]

private instance sectionCalculus_zeroConnection :
    SectionCalculus (trivialBundle n M r) zeroConnection.value :=
  native_smooth_bundle_section_calculus _ _

/-- On a compact Kähler manifold, a locally constant subsheaf of finite rank of the horizontal
sections of the trivial bundle is a direct summand. -/
example [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    [ExteriorTheory ℝ (Coordinates n) M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [Nonempty M] (eta : KahlerStructure n M) (F : CoefficientSheaf (M := M))
    (hF : LocallyConstantFinite F)
    (i : F ⟶ horizontalSheaf (trivialBundle n M r) zeroConnection.value) [Mono i] :
    Nonempty (SplitMono i) := by
  obtain ⟨p, hp⟩ := pluriharmonic_flat_horizontals_semisimple eta _ standardMetric zeroConnection
    isFlat_zeroConnection isPluriharmonic_standardMetric F hF i inferInstance
  exact ⟨⟨p, hp⟩⟩

/-! ### The one-point manifold -/

private instance subsingleton_forms (p : ℕ) :
    Subsingleton (Coordinates 0 [⋀^Fin (p + 1)]→L[ℝ] ℝ) :=
  ⟨fun f g ↦ by
    ext v
    have hv : v 0 = 0 := Subsingleton.elim _ _
    rw [f.map_coord_zero 0 hv, g.map_coord_zero 0 hv]⟩

private instance exteriorTheory_point : ExteriorTheory ℝ (Coordinates 0) (Coordinates 0) where
  smooth p α := by
    have h : exteriorDerivative ℝ (Coordinates 0) (Coordinates 0) α.val = 0 :=
      funext fun x ↦ subsingleton_forms p |>.elim _ _
    rw [h]
    exact (smoothForms ℝ (Coordinates 0) (Coordinates 0) ⊤ (p + 1)).zero_mem
  add p _ _ := funext fun _ ↦ (subsingleton_forms p).elim _ _
  smul p _ _ := funext fun _ ↦ (subsingleton_forms p).elim _ _
  square_zero p _ := funext fun _ ↦ (subsingleton_forms (p + 1)).elim _ _

private def kahlerPoint : KahlerStructure 0 (Coordinates 0) where
  form := 0
  type _ _ _ := rfl
  positive _ v hv := absurd (Subsingleton.elim v 0) hv

/-- Over a point all hypotheses hold. -/
example : SemisimpleHorizontals (trivialBundle 0 (Coordinates 0) r) zeroConnection :=
  have : ConnectedSpace (Coordinates 0) := { toNonempty := ⟨0⟩ }
  pluriharmonic_flat_horizontals_semisimple kahlerPoint _ standardMetric zeroConnection
    isFlat_zeroConnection isPluriharmonic_standardMetric

end

end MathlibExtTest.AlgebraicGeometry.KahlerHiggsCorrespondencePluriharmonicFlatHorizontalsSemisimple
