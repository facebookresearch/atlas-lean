/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectAdditive
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectFunctor
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectExactRows
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Integral multiplication by two with coefficients in ℤ/4

The original short complex has zero incoming map and injective multiplication
by two as outgoing map. Tensoring on the left by ℤ/4 preserves finite colimits
and makes a nonzero kernel in the mapped row. The original coefficient maps
two and three have different values on the unit tensor. On the cokernel defect,
two acts by zero and three acts by the identity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace MathlibExtTest.HomologyComparisonIntegralFour

open CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.HomologyComparisonDefect

/-- The original coefficient group is the cyclic group of order four. -/
abbrev R := ZMod 4

/-- The original integer module has carrier universe zero. -/
abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The fixed tensor coefficient object retains its ℤ/4 carrier. -/
abbrev fourObject : ModuleCat.{0} ℤ := ModuleCat.of ℤ R

/-- The actual coefficient functor tensors by the original cyclic group. -/
abbrev F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorLeft fourObject

/-- Native module tensoring is additive. -/
instance F_additive : F.Additive := by
  dsimp only [F]
  infer_instance

/-- The native closed tensor adjunction supplies finite-colimit preservation. -/
instance F_rightExact : PreservesFiniteColimits F := by
  dsimp only [F]
  infer_instance

/-- The original integer row has zero incoming map and multiplication by two. -/
def sourceRow : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (0 : Z ⟶ Z) ((𝟙 Z) + (𝟙 Z)) (by simp)

/-- Integer multiplication by two is injective on the actual original carrier. -/
instance sourceRow_g_mono : Mono sourceRow.g :=
  (ModuleCat.mono_iff_injective sourceRow.g).2 (by
    intro x y h
    change x + x = y + y at h
    omega)

/-- The original zero-incoming row is exact because its outgoing map is monic. -/
lemma sourceRow_exact : sourceRow.Exact :=
  (ShortComplex.exact_iff_mono (S := sourceRow) rfl).2 (inferInstance)

/-- The original row has zero homology. -/
lemma sourceHomology_isZero : IsZero sourceRow.homology :=
  (ShortComplex.exact_iff_isZero_homology (S := sourceRow)).1 sourceRow_exact

/-- The actual image of the original homology object is zero. -/
lemma mappedSourceHomology_isZero : IsZero (F.obj sourceRow.homology) := by
  rw [IsZero.iff_id_eq_zero]
  have h : 𝟙 sourceRow.homology = 0 :=
    (IsZero.iff_id_eq_zero).1 sourceHomology_isZero
  rw [← F.map_id sourceRow.homology, h, Functor.map_zero]

/-- The mapped short complex retains the same three original integer tensor objects. -/
abbrev mappedRow := sourceRow.map F

/-- The original tensor unit inserts an actual coefficient into the mapped middle object. -/
def unitTensor : fourObject ⟶ F.obj Z :=
  ModuleCat.ofHom (TensorProduct.rid ℤ R).symm.toLinearMap

/-- The native tensor right unitor reads that original coefficient. -/
def tensorReadout : F.obj Z ⟶ fourObject :=
  ModuleCat.ofHom (TensorProduct.rid ℤ R).toLinearMap

/-- The unit tensor has the original pure-tensor value. -/
lemma unitTensor_apply (r : R) : unitTensor r = r ⊗ₜ[ℤ] (1 : ℤ) := rfl

/-- The actual tensor readout recovers every original cyclic coefficient. -/
@[simp]
lemma tensorReadout_unitTensor (r : R) : tensorReadout (unitTensor r) = r :=
  (TensorProduct.rid ℤ R).apply_symm_apply r

/-- The original coefficient transformation two is the sum of two identity transformations. -/
def twiceCoefficient : F ⟶ F := (𝟙 F) + (𝟙 F)

/-- The original coefficient transformation three adds one more identity transformation. -/
def thriceCoefficient : F ⟶ F := twiceCoefficient + (𝟙 F)

/-- Coefficient two has the actual doubled value on every tensor object. -/
lemma twiceCoefficient_apply (X : ModuleCat.{0} ℤ) (x : F.obj X) :
    twiceCoefficient.app X x = x + x := rfl

/-- Coefficient three retains the actual tripled value. -/
lemma thriceCoefficient_apply (X : ModuleCat.{0} ℤ) (x : F.obj X) :
    thriceCoefficient.app X x = (x + x) + x := rfl

/-- The original coefficient three is detected as three on the unit tensor. -/
lemma thriceCoefficient_detected :
    tensorReadout (thriceCoefficient.app Z (unitTensor (1 : R))) = 3 := by
  rw [thriceCoefficient_apply]
  change tensorReadout.hom ((unitTensor (1 : R) + unitTensor 1) + unitTensor 1) = 3
  rw [tensorReadout.hom.map_add, tensorReadout.hom.map_add,
    tensorReadout_unitTensor, tensorReadout_unitTensor, tensorReadout_unitTensor]
  norm_num

/-- The actual coefficient-three transformation is not the original identity. -/
lemma thriceCoefficient_ne_id : thriceCoefficient ≠ 𝟙 F := by
  intro h
  have hv := congrArg (fun τ : F ⟶ F => tensorReadout (τ.app Z (unitTensor (1 : R)))) h
  rw [thriceCoefficient_detected] at hv
  change (3 : R) = tensorReadout (unitTensor (1 : R)) at hv
  rw [tensorReadout_unitTensor] at hv
  norm_num at hv

/-- The mapped incoming map is the actual image of zero. -/
lemma mappedRow_f_zero : mappedRow.f = 0 := by
  change F.map (0 : Z ⟶ Z) = 0
  simp

/-- The mapped outgoing map is the original coefficient-two component. -/
lemma mappedRow_g_twice : mappedRow.g = twiceCoefficient.app Z := by
  change F.map ((𝟙 Z) + (𝟙 Z)) = ((𝟙 F) + (𝟙 F)).app Z
  rw [Functor.map_add, Functor.map_id]
  rfl

/-- The actual cycle map of coefficient two is zero by the mapped outgoing-map equation. -/
lemma cycles_twice_zero : cyclesMap (sourceRow.mapNatTrans twiceCoefficient) = 0 := by
  apply (cancel_mono mappedRow.iCycles).1
  rw [cyclesMap_i]
  change mappedRow.iCycles ≫ twiceCoefficient.app Z = 0 ≫ mappedRow.iCycles
  rw [← mappedRow_g_twice, mappedRow.iCycles_g, zero_comp]

/-- Homology of the actual coefficient-two row map is zero. -/
lemma homology_twice_zero : homologyMap (sourceRow.mapNatTrans twiceCoefficient) = 0 := by
  apply (cancel_epi mappedRow.homologyπ).1
  rw [homologyπ_naturality, cycles_twice_zero, zero_comp, comp_zero]

/-- Coefficient two therefore induces the zero map on the actual cokernel defect. -/
lemma cokernel_twice_zero : coefficientCokernel F F sourceRow twiceCoefficient = 0 := by
  apply (cancel_epi (cokernel.π (homologyCokernelComparison sourceRow F))).1
  rw [π_coefficientCokernel, homology_twice_zero, zero_comp, comp_zero]

/-- Coefficient three induces the identity on that same cokernel defect. -/
lemma cokernel_thrice_identity :
    coefficientCokernel F F sourceRow thriceCoefficient = 𝟙 (cokernelObj F sourceRow) := by
  rw [thriceCoefficient, coefficientCokernel_add, cokernel_twice_zero,
    coefficientCokernel_id, zero_add]

/-- Distinct original coefficient transformations are identified by the defect action. -/
lemma coefficientCokernel_not_injective :
    ¬ Function.Injective (coefficientCokernel F F sourceRow) := by
  intro h
  apply thriceCoefficient_ne_id
  apply h
  rw [cokernel_thrice_identity, coefficientCokernel_id]

/-- The kernel defect is zero because the actual original-homology source is zero. -/
lemma kernelDefect_isZero : IsZero (kernelObj F sourceRow) := by
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono (kernel.ι (homologyCokernelComparison sourceRow F))).1
  rw [Category.id_comp, zero_comp]
  exact mappedSourceHomology_isZero.eq_of_tgt _ _

end MathlibExtTest.HomologyComparisonIntegralFour
