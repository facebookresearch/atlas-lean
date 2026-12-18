/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdModuleCharts
public import MathlibExtTest.Algebra.Homology.ZModEightJointEquationData
public import Mathlib.LinearAlgebra.Pi

/-!
# A genuine third Z8 equation and an additional original diagonal image

The published noncommuting pair 2E01,2E10 is retained on the original
two-coordinate Z8 module. The third equation is x0-x1, and the additional
image is the diagonal map R→R². Their original intersections and quotients
change genuinely. The same original scalar-two coefficient retains all
four squares and kills the nonzero triple-kernel vector(4,4).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ZModEightThirdJointEquations

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.ZModEightJointEquations

/-- The genuine third original equation reads the difference of the two coordinates. -/
def slope : U ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom ((LinearMap.proj 0 : V →ₗ[R] R) - LinearMap.proj 1)

/-- The additional original image is the native diagonal map with both coordinates retained. -/
def diagonal : ModuleCat.of R R ⟶ U :=
  ModuleCat.ofHom (LinearMap.pi (fun _ : Fin 2 => (LinearMap.id : R →ₗ[R] R)))

/-- The retained original triple-kernel coordinate is four in both source coordinates. -/
def kdiag : V := ![4, 4]

/-- The new original vector is nonzero and satisfies all three actual zero equations. -/
theorem kdiag_values : kdiag ≠ 0 ∧
    kdiag ∈ (b.hom.ker ⊓ c.hom.ker) ⊓ slope.hom.ker := by decide

/-- The published first-pair kernel vector fails the genuine third original equation. -/
theorem old_pair_vector_not_third : slope k4 ≠ 0 := by decide

/-- The original scalar-two target coefficient is used in the third equation square. -/
def t : ModuleCat.of R R ⟶ ModuleCat.of R R := (2 : ℤ) • 𝟙 _

/-- The original common-source coefficient retains the third-equation square. -/
theorem slope_coefficient_square : slope ≫ t = u ≫ slope := by
  simp only [t, u, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.id_comp, Category.comp_id]

/-- The same original common-target coefficient retains the new diagonal-image square. -/
theorem diagonal_coefficient_square : diagonal ≫ u = t ≫ diagonal := by
  simp only [t, u, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.id_comp, Category.comp_id]

/-- The original nonidentity coefficient kills the retained nonzero triple-kernel vector. -/
theorem u_kdiag_zero : u kdiag = 0 := by decide

/-- The original three-image detector is four times the coordinate difference. -/
def thirdDetector : U ⟶ ModuleCat.of R R := ModuleCat.ofHom ((4 : R) • slope.hom)

/-- The three original images are annihilated by the actual detector. -/
theorem thirdDetector_annihilates :
    b ≫ thirdDetector = 0 ∧ c ≫ thirdDetector = 0 ∧ diagonal ≫ thirdDetector = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (4 : R) * (2 * x 1 - 0) = 0
    rw [sub_zero, ← mul_assoc]
    have h : (4 : R) * 2 = 0 := by decide
    rw [h, zero_mul]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (4 : R) * (0 - 2 * x 0) = 0
    rw [zero_sub, mul_neg, ← mul_assoc]
    have h : (4 : R) * 2 = 0 := by decide
    rw [h, zero_mul, neg_zero]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (4 : R) * (x - x) = 0
    rw [sub_self, mul_zero]

/-- The actual third-image detector keeps the original first-coordinate value four. -/
theorem thirdDetector_e0 : thirdDetector e0 = 4 := by decide

end MathlibExtTest.ZModEightThirdJointEquations
