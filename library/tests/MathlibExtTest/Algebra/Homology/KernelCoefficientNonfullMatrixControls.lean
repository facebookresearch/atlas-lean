/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectFibers
public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectRows
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# A source-fullness obstruction for exact matrix scalar restriction

Take k = ℤ/2 and A = M₂(k). Restrict A-modules to k-modules along the central
scalar map, and use the regular left A-module P. The map h(x)=E₀₁x is k-linear
but not A-linear: at E₁₀ and 1, A-linearity would identify E₀₀ with E₁₁.
The short complex has zero arrows, so its kernel comparison is invertible.
The intermediate morphism h followed by the inverse zero-kernel chart has a
nonzero source-defect class. Its translated target endpoint-fiber element has
zero comparison obstruction and no original coefficient lift. Every map below
is the native scalar restriction, matrix multiplication or kernel chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace KernelCoefficientNonfullMatrixControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.KernelCoefficientDefects

/-- The scalar field is the two-element residue field. -/
abbrev k := ZMod 2

/-- The coefficient ring is the two-by-two matrix ring over k. -/
abbrev A := Matrix (Fin 2) (Fin 2) k

/-- The original category consists of left A-modules. -/
abbrev C := ModuleCat.{0} A

/-- The target category consists of k-modules. -/
abbrev D := ModuleCat.{0} k

/-- The original source is the regular left A-module. -/
abbrev P : C := ModuleCat.of A A

/-- The actual coefficient functor forgets to the central k-scalar action. -/
abbrev F : C ⥤ D := ModuleCat.restrictScalars (algebraMap k A)

/-- The original short complex has three copies of P and zero arrows. -/
abbrev S : ShortComplex C := ShortComplex.ofZeros P P P

/-- The single-entry matrices below are E₀₁ and E₁₀. -/
def e01 : A := Matrix.single 0 1 1

/-- E₁₀ is the original A-scalar used to test source linearity. -/
def e10 : A := Matrix.single 1 0 1

/-- E₀₁ and E₁₀ do not commute in the original coefficient ring. -/
theorem matrix_products_ne : e01 * e10 ≠ e10 * e01 := by
  decide

/-- The target morphism h multiplies by E₀₁ on the left; it is k-linear. -/
def leftMultiply : F.obj P ⟶ F.obj P := ModuleCat.ofHom
  { toFun := fun x => e01 * x
    map_add' := fun x y => mul_add e01 x y
    map_smul' := fun r x => by
      change e01 * (algebraMap k A r * x) = algebraMap k A r * (e01 * x)
      rw [← mul_assoc, (Algebra.commutes r e01).eq.symm, mul_assoc] }

/-- The displayed target map takes 1 to E₀₁. -/
theorem leftMultiply_one : leftMultiply.hom (1 : A) = e01 := by
  change e01 * 1 = e01
  exact mul_one e01

/-- The displayed target map takes E₁₀ to E₀₁E₁₀. -/
theorem leftMultiply_e10 : leftMultiply.hom e10 = e01 * e10 := by
  rfl

/-- No original A-linear map becomes h after scalar restriction. -/
theorem leftMultiply_not_original (l : P ⟶ P) : F.map l ≠ leftMultiply := by
  intro hl
  have h1 := congrArg (fun f : F.obj P ⟶ F.obj P => f.hom (1 : A)) hl
  have h10 := congrArg (fun f : F.obj P ⟶ F.obj P => f.hom e10) hl
  change l.hom (1 : A) = e01 * 1 at h1
  rw [mul_one] at h1
  change l.hom e10 = e01 * e10 at h10
  have hm := l.hom.map_smul e10 (1 : A)
  change l.hom (e10 * 1) = e10 * l.hom (1 : A) at hm
  rw [mul_one, h10, h1] at hm
  exact matrix_products_ne hm

/-- The actual map on End(P) is not surjective, despite exactness and faithfulness. -/
theorem original_endomorphism_map_not_surjective :
    ¬ Function.Surjective (F.map : (P ⟶ P) → (F.obj P ⟶ F.obj P)) := by
  intro h
  obtain ⟨l, hl⟩ := h leftMultiply
  exact leftMultiply_not_original l hl

/-- Restriction of scalars is faithful at the actual functor F. -/
example : F.Faithful := inferInstance

/-- The same native coefficient functor preserves finite limits. -/
example : PreservesFiniteLimits F := inferInstance

/-- The zero-kernel chart identifies the original kernel with P. -/
def zeroKernelIso : kernel S.g ≅ P := kernelZeroIsoSource

/-- The intermediate primitive h ⋆ F(chart⁻¹) lies in the actual mapped kernel object. -/
def primitive : F.obj P ⟶ F.obj (kernel S.g) :=
  leftMultiply ≫ F.map zeroKernelIso.inv

/-- The intermediate primitive has no original kernel-Hom preimage. -/
theorem primitive_not_source_image : primitive ∉ sourceImage (S := S) P F := by
  rintro ⟨l, hl⟩
  let a : P ⟶ P := l ≫ zeroKernelIso.hom
  have ha : F.map a = leftMultiply := by
    dsimp [a]
    rw [F.map_comp, hl]
    change (leftMultiply ≫ F.map zeroKernelIso.inv) ≫ F.map zeroKernelIso.hom =
      leftMultiply
    rw [Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]
  exact leftMultiply_not_original a ha

/-- The source-defect class of the displayed primitive is nonzero. -/
theorem primitive_source_class_nonzero :
    (QuotientAddGroup.mk primitive : sourceDefect (S := S) P F) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff] at h
  exact primitive_not_source_image h

/-- The particular native kernel comparison is invertible. -/
instance kernelComparison_isIso : IsIso (kernelComparison S.g F) := by
  infer_instance

/-- The nonzero source class remains nonzero in the combined coefficient quotient. -/
theorem primitive_combined_class_nonzero :
    sourceDefectMap (S := S) P F (QuotientAddGroup.mk primitive) ≠ 0 := by
  intro h
  apply primitive_source_class_nonzero
  apply sourceDefectMap_injective (S := S) P F
  exact h.trans (map_zero (sourceDefectMap (S := S) P F)).symm

/-- The original zero morphism is a base in the zero endpoint fiber. -/
def base : S.endpointFiber (0 : P ⟶ P) := ⟨0, by simp⟩

/-- Translate the actual mapped base by the compared intermediate primitive. -/
def target : (S.map F).endpointFiber (F.map (0 : P ⟶ P)) :=
  kernelFiberTranslate (primitive ≫ kernelComparison S.g F) (endpointFiberMap F base)

/-- The actual target difference is exactly primitive ⋆ κ. -/
theorem target_difference :
    kernelFiberDifference target (endpointFiberMap F base) =
      primitive ≫ kernelComparison S.g F := by
  exact kernelFiberDifference_translate _ _

/-- The target's comparison obstruction vanishes because a primitive exists. -/
theorem target_comparison_obstruction_zero :
    comparisonObstruction (S := S) P F base target = 0 := by
  apply (comparisonObstruction_eq_zero_iff (S := S) P F base target).2
  exact ⟨primitive, target_difference.symm⟩

/-- The target's original coefficient lifting obstruction is nonzero. -/
theorem target_coefficient_obstruction_nonzero :
    kernelFiberCoefficientObstruction (S := S) P F base target ≠ 0 := by
  intro h
  apply primitive_combined_class_nonzero
  rw [sourceDefectMap_primitive (S := S) P F base target primitive target_difference]
  exact h

/-- The target has no original lift although its kernel comparison is an isomorphism. -/
theorem target_no_original_lift :
    ¬ ∃ x : S.endpointFiber (0 : P ⟶ P), endpointFiberMap F x = target := by
  intro h
  exact target_coefficient_obstruction_nonzero
    ((kernelFiberCoefficientObstruction_eq_zero_iff (S := S) P F base target).2 h)

/-- The exact source-defect row is short exact for this actual restriction functor. -/
example : (defectShortComplex (S := S) P F).ShortExact :=
  defectShortComplex_shortExact (S := S) P F

/-- In this exact coefficient model, source defects exhaust all combined obstructions. -/
example : Function.Bijective (sourceDefectMap (S := S) P F) :=
  sourceDefectMap_bijective (S := S) P F

end KernelCoefficientNonfullMatrixControls
