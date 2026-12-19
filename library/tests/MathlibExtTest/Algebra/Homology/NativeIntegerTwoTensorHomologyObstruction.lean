/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeLocalHomologyMappedClassObstruction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Original integer row and actual nonflat tensor homology obstruction

The original row has zero first map and multiplication by two as its
second map on the integers. Its homology is zero by original
monicity. Tensor-right by ZMod two kills that original second map.
The native inverse left unitor then gives a nonzero actual mapped
homology class. This class rules out the original local homology
preservation dictionary without assuming a comparison failure.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace NativeIntegerTwoTensorHomologyObstruction

open CategoryTheory CategoryTheory.Limits MonoidalCategory

abbrev C := ModuleCat.{0} ℤ

/-- The original integer module is the native tensor unit. -/
abbrev Z : C := ModuleCat.of ℤ ℤ

/-- The actual coefficient module is ZMod two over the integers. -/
abbrev T : C := ModuleCat.of ℤ (ZMod 2)

/-- The actual native coefficient functor is tensor-right by ZMod two. -/
abbrev H : C ⥤ C := tensorRight T

/-- The original integer second map is the sum of two identities. -/
def twoMap : Z ⟶ Z := 𝟙 Z + 𝟙 Z

/-- Original multiplication by two is monic over the integers. -/
instance twoMap_mono : Mono twoMap where
  right_cancellation := by
    intro P f g h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun u : P ⟶ Z => u.hom x) h
    change f.hom x + f.hom x = g.hom x + g.hom x at hx
    omega

/-- The original integer row retains its actual zero map and monic second map. -/
def originalRow : ShortComplex C :=
  ShortComplex.mk (0 : Z ⟶ Z) twoMap (by simp)

/-- The original row's native cycle inclusion is zero by actual integer monicity. -/
theorem original_iCycles_zero : originalRow.iCycles = 0 := by
  apply (cancel_mono twoMap).mp
  simpa only [originalRow, Category.zero_comp] using originalRow.iCycles_g

/-- The original row has zero cycles, using the native monic cycle inclusion. -/
theorem original_cycles_isZero : IsZero originalRow.cycles := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono originalRow.iCycles).mp
  rw [Category.id_comp, original_iCycles_zero, Category.zero_comp]

/-- The actual original integer homology object is zero. -/
theorem original_homology_isZero : IsZero originalRow.homology := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi originalRow.homologyπ).mp
  have hπ : originalRow.homologyπ = 0 := original_cycles_isZero.eq_of_src _ _
  rw [Category.comp_id, hπ, Category.comp_zero, Category.zero_comp]

/-- The original row is exact by its computed native zero homology object. -/
theorem originalRow_exact : originalRow.Exact :=
  (ShortComplex.exact_iff_isZero_homology originalRow).mpr original_homology_isZero

/-- Tensor-right actually kills the original integer multiplication-by-two map. -/
theorem map_twoMap_zero : H.map twoMap = 0 := by
  rw [twoMap, H.map_add, H.map_id]
  apply (cancel_mono (λ_ T).hom).mp
  simp only [Preadditive.add_comp, Category.id_comp, Category.zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (λ_ T).hom.hom x + (λ_ T).hom.hom x = 0
  rw [← two_mul]
  norm_num

/-- The actual coefficient-mapped original row is retained as a native short complex. -/
abbrev mappedRow := originalRow.map H

/-- The actual mapped row has zero first differential. -/
theorem mapped_f_zero : mappedRow.f = 0 := by
  change H.map (0 : Z ⟶ Z) = 0
  exact H.map_zero _ _

/-- The actual mapped row also has zero second differential. -/
theorem mapped_g_zero : mappedRow.g = 0 := map_twoMap_zero

/-- The native inverse left unitor supplies an original point in mapped integer cycles. -/
def originalTensorCycle : T ⟶ mappedRow.cycles :=
  mappedRow.liftCycles (λ_ T).inv (by rw [mapped_g_zero, Category.comp_zero])

/-- The actual original mapped homology point comes from that native tensor cycle. -/
def originalTensorClass : T ⟶ mappedRow.homology :=
  originalTensorCycle ≫ mappedRow.homologyπ

/-- The original native tensor homology class is nonzero. -/
theorem originalTensorClass_ne_zero : originalTensorClass ≠ 0 := by
  intro h
  letI := mappedRow.isIso_homologyπ mapped_f_zero
  have hc : originalTensorCycle = 0 := by
    apply (cancel_mono mappedRow.homologyπ).mp
    simpa only [originalTensorClass, Category.zero_comp] using h
  have hu : (λ_ T).inv = 0 := by
    rw [← mappedRow.liftCycles_i (λ_ T).inv
      (by rw [mapped_g_zero, Category.comp_zero])]
    change originalTensorCycle ≫ mappedRow.iCycles = 0
    rw [hc, Category.zero_comp]
  have hi : (𝟙 T) = (0 : T ⟶ T) := by
    rw [← (λ_ T).inv_hom_id, hu, Category.zero_comp]
  have hx := congrArg (fun f : T ⟶ T => f.hom (1 : ZMod 2)) hi
  change (1 : ZMod 2) = 0 at hx
  norm_num at hx

/-- The actual nonzero mapped point obstructs the original local homology dictionary. -/
theorem not_preserves_original_left_homology : ¬ H.PreservesLeftHomologyOf originalRow :=
  ShortComplex.not_preservesLeftHomologyOf_of_exact_original_nonzero_mapped_class
    H originalRow originalRow_exact originalTensorClass originalTensorClass_ne_zero

/-- The same actual original point rules out global homology preservation by this coefficient. -/
theorem tensorRight_not_preserves_homology : ¬ H.PreservesHomology :=
  ShortComplex.not_preservesHomology_of_exact_original_nonzero_mapped_class
    H originalRow originalRow_exact originalTensorClass originalTensorClass_ne_zero

end NativeIntegerTwoTensorHomologyObstruction
