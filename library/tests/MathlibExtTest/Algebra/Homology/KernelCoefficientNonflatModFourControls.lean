/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientComparisonCokernel
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero mapped doubling with a kernel-comparison defect

Use the original morphism two : ℤ → ℤ in the integer module category and
F = - ⊗ ℤ/4. Its mapped endomorphism is nonzero but square-zero. The original
kernel is zero, whereas the actual mapped doubling factors nontrivially through
its own kernel. Hence the kernel comparison has zero source and a nonzero target
Hom class. Source-fullness defects vanish in this model, while the comparison
and combined lifting obstructions of the translated target fiber are nonzero.
This retains the original integer map and the native tensor functor throughout.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace KernelCoefficientNonflatModFourControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex MonoidalCategory
open CategoryTheory.ShortComplex.KernelCoefficientDefects

/-- Work in the abelian category of integer modules. -/
abbrev C := ModuleCat.{0} ℤ

/-- The original source object is the rank-one free integer module. -/
abbrev Z : C := ModuleCat.of ℤ ℤ

/-- The actual tensor coefficient is the integer module ℤ/4. -/
abbrev T : C := ModuleCat.of ℤ (ZMod 4)

/-- The coefficient functor is native right tensoring by T. -/
abbrev F : C ⥤ C := tensorRight T

/-- The original integer morphism is twice the identity. -/
def two : Z ⟶ Z := 𝟙 Z + 𝟙 Z

/-- The original morphism four is the sum of two copies of two. -/
def four : Z ⟶ Z := two + two

/-- Use the original one-zero short complex Z --0→ Z --two→ Z. -/
abbrev S : ShortComplex C := ShortComplex.mk (0 : Z ⟶ Z) two (by simp)

/-- Integer doubling is monic on the original rank-one free module. -/
instance original_two_mono : Mono two := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  change x + x = y + y at h
  omega

/-- The twofold original composition is the original scalar four. -/
theorem two_comp_two : two ≫ two = four := by
  simp only [two, four, Preadditive.add_comp, Category.id_comp]

/-- Native tensoring kills scalar four, by the tensor-unit chart to ℤ/4. -/
theorem tensor_four_zero : F.map four = 0 := by
  rw [four, F.map_add, two, F.map_add, F.map_id]
  apply (cancel_mono (λ_ T).hom).1
  simp only [Preadditive.add_comp, Category.id_comp, Limits.zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((λ_ T).hom.hom x + (λ_ T).hom.hom x) +
    ((λ_ T).hom.hom x + (λ_ T).hom.hom x) = 0
  rw [← two_mul, ← two_mul, ← mul_assoc,
    show (2 : ZMod 4) * 2 = 0 from by decide, zero_mul]

/-- The actual mapped doubling is square-zero. -/
theorem tensor_two_square_zero : F.map two ≫ F.map two = 0 := by
  rw [← F.map_comp, two_comp_two, tensor_four_zero]

/-- The actual mapped doubling is nonzero, witnessed at the tensor-unit value 1. -/
theorem tensor_two_nonzero : F.map two ≠ 0 := by
  intro h
  have hu := congrArg (fun f : F.obj Z ⟶ F.obj Z =>
    (λ_ T).inv ≫ f ≫ (λ_ T).hom) h
  rw [two, F.map_add, F.map_id] at hu
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
    Category.comp_id, Iso.inv_hom_id, Limits.comp_zero, Limits.zero_comp] at hu
  have h1 := congrArg (fun f : T ⟶ T => f.hom (1 : ZMod 4)) hu
  change (1 : ZMod 4) + 1 = 0 at h1
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) h1

/-- A nonzero square-zero endomorphism cannot be monic. -/
theorem tensor_two_not_mono : ¬ Mono (F.map two) := by
  intro h
  have := h
  apply tensor_two_nonzero
  apply (cancel_mono (F.map two)).1
  rw [tensor_two_square_zero, Limits.zero_comp]

/-- The original kernel of S.g is zero because original doubling is monic. -/
theorem original_kernel_isZero : IsZero (kernel S.g) :=
  isZero_kernel_of_mono S.g

/-- Native additive tensoring sends this actual zero kernel object to a zero object. -/
theorem mapped_original_kernel_isZero : IsZero (F.obj (kernel S.g)) :=
  F.map_isZero original_kernel_isZero

/-- The kernel comparison has zero source and is therefore monic. -/
instance comparison_mono : Mono (kernelComparison S.g F) :=
  mapped_original_kernel_isZero.mono _

/-- Every intermediate morphism into F(ker S.g) is zero in this model. -/
theorem intermediate_zero (v : F.obj Z ⟶ F.obj (kernel S.g)) : v = 0 :=
  mapped_original_kernel_isZero.eq_zero_of_tgt v

/-- Every source-defect class vanishes: its underlying intermediate group is zero. -/
theorem source_defect_zero (x : sourceDefect (S := S) Z F) : x = 0 := by
  refine QuotientAddGroup.induction_on x ?_
  intro v
  rw [intermediate_zero v]
  rfl

/-- The mapped doubling itself lifts to its actual kernel, since its square is zero. -/
def targetKernelPrimitive : F.obj Z ⟶ kernel (F.map S.g) :=
  kernel.lift (F.map S.g) (F.map two) (by exact tensor_two_square_zero)

/-- The displayed target kernel primitive composes to the actual mapped doubling. -/
@[reassoc]
theorem targetKernelPrimitive_ι :
    targetKernelPrimitive ≫ kernel.ι (F.map S.g) = F.map two :=
  kernel.lift_ι _ _ _

/-- The target kernel primitive is nonzero because mapped doubling is nonzero. -/
theorem targetKernelPrimitive_nonzero : targetKernelPrimitive ≠ 0 := by
  intro h
  have hi := congrArg (fun k : F.obj Z ⟶ kernel (F.map S.g) =>
    k ≫ kernel.ι (F.map S.g)) h
  rw [targetKernelPrimitive_ι, Limits.zero_comp] at hi
  exact tensor_two_nonzero hi

/-- No intermediate morphism can compare to the nonzero target primitive. -/
theorem targetKernelPrimitive_not_comparison_range :
    targetKernelPrimitive ∉
      (Preadditive.rightComp (F.obj Z) (kernelComparison S.g F)).range := by
  rintro ⟨v, hv⟩
  change v ≫ kernelComparison S.g F = targetKernelPrimitive at hv
  rw [intermediate_zero v, Limits.zero_comp] at hv
  exact targetKernelPrimitive_nonzero hv.symm

/-- The actual target primitive has a nonzero comparison-defect class. -/
theorem target_comparison_class_nonzero :
    (QuotientAddGroup.mk targetKernelPrimitive : comparisonDefect (S := S) Z F) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff] at h
  exact targetKernelPrimitive_not_comparison_range h

/-- Its class in the original coefficient quotient is also nonzero. -/
theorem target_coefficient_class_nonzero :
    (QuotientAddGroup.mk targetKernelPrimitive :
      (F.obj Z ⟶ kernel (F.map S.g)) ⧸
        (kernelFiberCoefficientHomMap (S := S) Z F).range) ≠ 0 :=
  coefficient_class_ne_zero_of_comparison (S := S) Z F targetKernelPrimitive
    targetKernelPrimitive_not_comparison_range

/-- The primitive has a nonzero categorical cokernel readout, without mapped projectivity. -/
theorem target_categorical_readout_nonzero :
    comparisonCokernelReadout (S := S) Z F (QuotientAddGroup.mk targetKernelPrimitive) ≠ 0 := by
  intro h
  apply target_comparison_class_nonzero
  apply comparisonCokernelReadout_injective (S := S) Z F
  exact h.trans (map_zero (comparisonCokernelReadout (S := S) Z F)).symm

/-- The original zero morphism is an original base lift of the zero endpoint. -/
def base : S.endpointFiber (0 : Z ⟶ Z) := ⟨0, by simp⟩

/-- The target fiber element is translation of the actual mapped base by the primitive. -/
def target : (S.map F).endpointFiber (F.map (0 : Z ⟶ Z)) :=
  kernelFiberTranslate targetKernelPrimitive (endpointFiberMap F base)

/-- The target difference retains the displayed nonzero kernel primitive. -/
theorem target_difference :
    kernelFiberDifference target (endpointFiberMap F base) = targetKernelPrimitive :=
  kernelFiberDifference_translate _ _

/-- The target fiber element has a nonzero comparison obstruction. -/
theorem target_comparison_obstruction_nonzero :
    comparisonObstruction (S := S) Z F base target ≠ 0 := by
  rw [comparisonObstruction, target_difference]
  exact target_comparison_class_nonzero

/-- The actual target fiber element has no original coefficient preimage. -/
theorem target_no_original_lift :
    ¬ ∃ x : S.endpointFiber (0 : Z ⟶ Z), endpointFiberMap F x = target :=
  no_original_lift_of_comparisonObstruction_ne_zero (S := S) Z F base target
    target_comparison_obstruction_nonzero

/-- The quotient defect row remains short exact although F does not preserve original doubling. -/
example : (defectShortComplex (S := S) Z F).ShortExact :=
  defectShortComplex_shortExact (S := S) Z F

/-- The native six-term sequence applies to the actual source-image inclusion and κ-postmap. -/
example :
    (kernelCokernelCompSequence
      (AddCommGrpCat.ofHom (sourceImage (S := S) Z F).subtype)
      (AddCommGrpCat.ofHom
        (Preadditive.rightComp (F.obj Z) (kernelComparison S.g F)))).Exact :=
  kernelCokernelCompSequence_exact _ _

end KernelCoefficientNonflatModFourControls
