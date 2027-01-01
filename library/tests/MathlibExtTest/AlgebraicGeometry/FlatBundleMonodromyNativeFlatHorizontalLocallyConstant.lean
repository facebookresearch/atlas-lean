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
import MathlibExt.AlgebraicGeometry.FlatBundleMonodromyNativeFlatHorizontalLocallyConstant

/-! # Tests for horizontal sections of a flat connection -/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open scoped Manifold Matrix.Norms.Elementwise

namespace MathlibExtTest.AlgebraicGeometry.FlatBundleMonodromyNativeFlatHorizontalLocallyConstant

noncomputable section

private abbrev line : SmoothComplexBundle 1 (Coordinates 1) 1 where
  count := 1
  core := trivialVectorBundleCore ℂ (Coordinates 1) (FiberCoordinates 1) (Fin 1)
  smooth _ _ := contMDiffOn_const

private theorem chartConnectionMatrix_const (L : Coordinates 1 →L[ℝ] Matrices 1)
    (i : Fin line.count) (a : Coordinates 1) :
    chartConnectionMatrix line (fun _ _ ↦ L) i a = fun _ ↦ L := by
  classical
  funext z
  have hz : z ∈ chartDomain ℝ (Coordinates 1) (Coordinates 1) (frameOpen line i) a := by
    rw [chartDomain, extChartAt_model_space_eq_id]
    exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  rw [chartConnectionMatrix, dite_eq_left hz, extChartAt_model_space_eq_id]
  exact (congrArg L.comp mfderiv_id).trans (ContinuousLinearMap.comp_id L)

private theorem transitionMatrix_line (i j : Fin line.count) :
    transitionMatrix line i j = fun _ ↦ 1 := by
  funext x
  exact LinearMap.toMatrix_id _

/-- The connection `d + L` on the trivial line bundle over `ℂ`, for a constant one-form `L`. -/
private def constantConnection (L : Coordinates 1 →L[ℝ] Matrices 1) : SmoothConnection line where
  matrix _ _ := L
  smooth i a := by
    rw [chartConnectionMatrix_const]
    exact contDiffOn_const
  transition i j x hx u := by
    rw [transitionMatrix_line, mfderivWithin_const]
    simp

private theorem isFlat_constantConnection (L : Coordinates 1 →L[ℝ] Matrices 1) :
    IsFlat line (constantConnection L) := by
  classical
  intro i x _ u v
  have h : ∀ w, (fun y ↦ chartOneFormValue line (constantConnection L).value i x y w) =
      fun _ ↦ L w := fun w ↦ by
    funext y
    refine Eq.trans ?_ (congrArg (fun T ↦ T y w) (chartConnectionMatrix_const L i x))
    unfold chartOneFormValue chartConnectionMatrix
    split_ifs <;> rfl
  have hcomm : L u * L v = L v * L u := by
    ext a b
    simp [Matrix.mul_apply, Subsingleton.elim a 0, Subsingleton.elim b 0, mul_comm]
  simp only [curvatureValue, exteriorOneForm, h, fderivWithin_fun_const]
  change (0 : Matrices 1) - 0 + L u * L v - L v * L u = 0
  rw [hcomm]
  simp

/-- The theorem applies to a connection that need not be zero: around each point there is an open
set on which the sections of the horizontal sheaf are identified with locally constant functions.
The instance `SectionCalculus` is given by `native_smooth_bundle_section_calculus`. -/
example (L : Coordinates 1 →L[ℝ] Matrices 1) [SectionCalculus line (constantConnection L).value]
    (x : Coordinates 1) : ∃ U : Opens (Coordinates 1), x ∈ U ∧ ∃ k : ℕ,
      Nonempty ((horizontalSheaf line (constantConnection L).value).obj.obj (op U) ≃ₗ[ℂ]
        LocallyConstant U (FiberCoordinates k)) := by
  obtain ⟨U, hxU, k, e, -⟩ := native_flat_horizontal_locally_constant 1 1 line
    (constantConnection L) (isFlat_constantConnection L) x
  exact ⟨U, hxU, k, ⟨e U le_rfl⟩⟩

end

end MathlibExtTest.AlgebraicGeometry.FlatBundleMonodromyNativeFlatHorizontalLocallyConstant
