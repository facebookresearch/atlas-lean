/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.NativeComparisonLocalTargetReflection
public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientProducts

/-!
# Actual selected product coefficients detect original native comparison failure

For a family of target coefficient functors E_j:D→K, a selected actual
coordinate E_j determines a natural retract of the native product target.
An actual original-mono failure after E_j obstructs the product-target image
mono, hence its original kernel comparison epi; the dual epi failure obstructs
cokernel comparison mono. Only a selected coordinate and native products are
needed, not finite index sets or expected aggregate comparison outcomes.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

open WeightedKernel

universe uC vC uD vD uK vK uJ

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {K : Type uK} [Category.{vK} K] [Abelian K]
  {J : Type uJ} [HasProductsOfShape J K]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (E : J → D ⥤ K)
  [∀ j, (E j).PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y)

attribute [local instance] coefficientProduct_preservesZero

/-- **An actual selected target coefficient mono failure obstructs product comparison epi.**
For original mono f and coordinate j with E_j(Ff) nonmono, the original
coordinate natural retract of the native product would descend product-image
monicity to E_j(Ff). Thus product(Ff) is nonmono and its native original
kernel comparison non-epi, with no expected product/kernel model or finite-index premise.

Source: derived here.
-/
theorem kernelComparison_not_epi_of_target_product_component_failure [Mono f] [HasKernel f]
    (j : J) (h : ¬ Mono ((E j).map (F.map f))) :
    ¬ Epi (kernelComparison f
      (F ⋙ (Functor.pi' E ⋙ (Pi.functor J : (J → K) ⥤ K)))) := by
  let P := Functor.pi' E ⋙ (Pi.functor J : (J → K) ⥤ K)
  letI : P.PreservesZeroMorphisms := coefficientProduct_preservesZero E
  apply not_epi_kernelComparison_of_not_mono_map (F ⋙ P) f
  intro hP
  letI := hP
  exact h (coefficientRetract_mono (coefficientProductRetract E j) (F.map f))

/-- **An actual selected target coefficient epi failure obstructs product comparison mono.**
For original epi f and coordinate j with E_j(Ff) non-epi, the native
product coordinate retract would descend product-image epi to that original
component. Therefore the product native cokernel comparison is nonmono. The
result retains the original selected target map, without finiteness or expected product outcomes.

Source: derived here.
-/
theorem cokernelComparison_not_mono_of_target_product_component_failure [Epi f] [HasCokernel f]
    (j : J) (h : ¬ Epi ((E j).map (F.map f))) :
    ¬ Mono (cokernelComparison f
      (F ⋙ (Functor.pi' E ⋙ (Pi.functor J : (J → K) ⥤ K)))) := by
  let P := Functor.pi' E ⋙ (Pi.functor J : (J → K) ⥤ K)
  letI : P.PreservesZeroMorphisms := coefficientProduct_preservesZero E
  apply not_mono_cokernelComparison_of_not_epi_map (F ⋙ P) f
  intro hP
  letI := hP
  exact h (coefficientRetract_epi (coefficientProductRetract E j) (F.map f))

end CategoryTheory.Limits
