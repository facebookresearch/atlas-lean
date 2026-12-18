/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdExactFunctorComparison
public import MathlibExt.Algebra.Homology.IteratedThirdModuleCharts
public import MathlibExtTest.Algebra.Homology.NonflatHeterogeneousJointCoefficient

/-!
# The actual nonflat tensor coefficient also misses a third-kernel value

Retain the published original integer scalar-two equation, zero equation
to the two-coordinate integer target and the native tensor-right Z8
coefficient. The third equation is original integer scalar four. Its
native mapped third kernel has a nonzero original tensor-four value,
whereas the mapped original third kernel is zero. The actual third
comparison is therefore not epic or invertible; no tensor-exactness or
result-isomorphism hypothesis is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatIteratedThirdCoefficient

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.NonflatHeterogeneousJointCoefficient
open scoped TensorProduct

/-- The actual third original equation is scalar four on the same integer source. -/
def e : Z ⟶ Z := (4 : ℤ) • 𝟙 Z

/-- Actual original first injectivity makes the original three-equation kernel zero. -/
theorem original_thirdKernel_isZero : IsZero (iteratedThirdKernel b c e) := by
  letI : Mono b := first_equation_mono
  have hi : iteratedThirdKernelι b c e = 0 := by
    apply (cancel_mono b).mp
    rw [iteratedThirdKernelι_first, zero_comp]
  exact IsZero.of_mono_eq_zero (iteratedThirdKernelι b c e) hi

/-- The actual additive tensor coefficient maps the original third zero object to zero. -/
theorem image_thirdKernel_isZero : IsZero (F.obj (iteratedThirdKernel b c e)) :=
  F.map_isZero original_thirdKernel_isZero

/-- The same original nonzero tensor four satisfies all three actual mapped equations. -/
theorem w_third_equations :
    w ∈ ((F.map b).hom.ker ⊓ (F.map c).hom.ker) ⊓ (F.map e).hom.ker := by
  refine ⟨w_joint_equations, ?_⟩
  change F.map e w = 0
  rw [e, F.map_zsmul, F.map_id]
  change (4 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (4 : ZMod 8)) = 0
  rw [← TensorProduct.tmul_smul]
  have hz : (4 : ℤ) • (4 : ZMod 8) = 0 := by decide
  rw [hz, TensorProduct.tmul_zero]

/-- The original three-intersection chart earns the actual native target third-kernel value. -/
def targetThirdFour : iteratedThirdKernel (F.map b) (F.map c) (F.map e) :=
  (iteratedThirdModuleKernelIso (F.map b) (F.map c) (F.map e)).inv
    ⟨w, w_third_equations⟩

/-- The actual total third-kernel inclusion reads the same original tensor-four value. -/
theorem targetThirdFour_inclusion :
    iteratedThirdKernelι (F.map b) (F.map c) (F.map e) targetThirdFour = w :=
  congrArg (fun f : ModuleCat.of ℤ
      (((F.map b).hom.ker ⊓ (F.map c).hom.ker) ⊓ (F.map e).hom.ker) ⟶ F.obj Z =>
    f ⟨w, w_third_equations⟩)
    (iteratedThirdModuleKernelIso_inv_ι (F.map b) (F.map c) (F.map e))

/-- The retained actual target third-kernel tensor value is nonzero. -/
theorem targetThirdFour_nonzero : targetThirdFour ≠ 0 := by
  intro h
  have hv := congrArg (iteratedThirdKernelι (F.map b) (F.map c) (F.map e)) h
  rw [targetThirdFour_inclusion, map_zero] at hv
  exact w_nonzero hv

/-- The actual tensor third comparison misses the original nonzero target tensor-four value. -/
theorem tensor_thirdKernelComparison_not_surjective :
    ¬ Function.Surjective (iteratedThirdKernelComparison F b c e) := by
  intro h
  obtain ⟨q, hq⟩ := h targetThirdFour
  have hq0 : q = 0 := congrArg
    (fun f : F.obj (iteratedThirdKernel b c e) ⟶ F.obj (iteratedThirdKernel b c e) => f q)
    (image_thirdKernel_isZero.eq_of_src (𝟙 _) 0)
  rw [hq0, map_zero] at hq
  exact targetThirdFour_nonzero hq.symm

/-- This actual coefficient third comparison is not epic, so its shape hypotheses matter. -/
theorem tensor_thirdKernelComparison_not_epi :
    ¬ Epi (iteratedThirdKernelComparison F b c e) := by
  intro h
  exact tensor_thirdKernelComparison_not_surjective ((ModuleCat.epi_iff_surjective _).mp h)

/-- The actual nonflat coefficient third comparison is not an isomorphism. -/
theorem tensor_thirdKernelComparison_not_isIso :
    ¬ IsIso (iteratedThirdKernelComparison F b c e) := by
  intro h
  letI := h
  exact tensor_thirdKernelComparison_not_epi inferInstance

end MathlibExtTest.NonflatIteratedThirdCoefficient
