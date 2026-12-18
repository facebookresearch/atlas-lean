/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosLimitComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.ModuleRoosEventuallyEpimorphic
public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The original Roos short complex as a coefficient-natural functor

The existing limit-to-product-to-product short complex keeps its original
objects and maps. Actual tower morphisms give a functor to short complexes.
The native limit.post and product comparisons give its additive coefficient
map, without preservation assumptions. Specified product/kernel preservation
earns its component Isos. Eventual module transition epis make the original
short complex short exact, without a linear section or a derived-limit premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD uR vR

namespace CategoryTheory.Limits

section Generic

variable {C : Type u} [Category.{v} C] [Preadditive C]
    [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C]

/-- The actual original inverse-limit and product maps give the short-complex morphism. -/
def sequentialLimitShortComplexMap {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialLimitShortComplex A ⟶ sequentialLimitShortComplex B where
  τ₁ := limMap α
  τ₂ := sequentialProductMap α
  τ₃ := sequentialProductMap α
  comm₁₂ := (sequentialLimitToProduct_naturality α).symm
  comm₂₃ := sequentialDifference_naturality α

/-- The original maps retain the identity of the native short complex. -/
theorem sequentialLimitShortComplexMap_id (A : ℕᵒᵖ ⥤ C) :
    sequentialLimitShortComplexMap (𝟙 A) = 𝟙 (sequentialLimitShortComplex A) := by
  apply ShortComplex.Hom.ext
  · change limMap (𝟙 A) = 𝟙 (limit A)
    exact (lim (J := ℕᵒᵖ) (C := C)).map_id A
  · change sequentialProductMap (𝟙 A) = 𝟙 (sequentialProduct A)
    exact sequentialProductMap_id A
  · change sequentialProductMap (𝟙 A) = 𝟙 (sequentialProduct A)
    exact sequentialProductMap_id A

/-- Composition is the original limit/product composition in all three positions. -/
theorem sequentialLimitShortComplexMap_comp {A B E : ℕᵒᵖ ⥤ C}
    (α : A ⟶ B) (β : B ⟶ E) :
    sequentialLimitShortComplexMap (α ≫ β) =
      sequentialLimitShortComplexMap α ≫ sequentialLimitShortComplexMap β := by
  apply ShortComplex.Hom.ext
  · change limMap (α ≫ β) = limMap α ≫ limMap β
    exact (lim (J := ℕᵒᵖ) (C := C)).map_comp α β
  · change sequentialProductMap (α ≫ β) = sequentialProductMap α ≫ sequentialProductMap β
    exact (sequentialProductMap_comp α β).symm
  · change sequentialProductMap (α ≫ β) = sequentialProductMap α ≫ sequentialProductMap β
    exact (sequentialProductMap_comp α β).symm

/-- All actual original Roos short complexes form a native functor of towers. -/
def sequentialLimitShortComplexFunctor : (ℕᵒᵖ ⥤ C) ⥤ ShortComplex C where
  obj := sequentialLimitShortComplex
  map {A B} α := sequentialLimitShortComplexMap (C := C) α
  map_id := sequentialLimitShortComplexMap_id
  map_comp := by
    intro A B E f g
    change sequentialLimitShortComplexMap (C := C) (f ≫ g) =
      sequentialLimitShortComplexMap (C := C) f ≫ sequentialLimitShortComplexMap (C := C) g
    exact sequentialLimitShortComplexMap_comp (C := C) f g

namespace SequentialRoos

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
    [HasCountableProducts D] [HasLimitsOfShape ℕᵒᵖ D]
    (H : C ⥤ D) [H.Additive]

/-- The original limit.post and product comparisons give the actual coefficient map. -/
def shortComplexCoefficientMap (A : ℕᵒᵖ ⥤ C) :
    (sequentialLimitShortComplex A).map H ⟶ sequentialLimitShortComplex (A ⋙ H) where
  τ₁ := limit.post A H
  τ₂ := productComparison H A
  τ₃ := productComparison H A
  comm₁₂ := limitPost_toProduct H A
  comm₂₃ := (productComparison_difference H A).symm

/-- Arbitrary tower maps preserve the actual three-component coefficient comparison. -/
theorem shortComplexCoefficientMap_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    H.mapShortComplex.map (sequentialLimitShortComplexMap α) ≫ shortComplexCoefficientMap H B =
      shortComplexCoefficientMap H A ≫
        sequentialLimitShortComplexMap (Functor.whiskerRight α H) := by
  apply ShortComplex.Hom.ext
  · change H.map (limMap α) ≫ limit.post B H =
      limit.post A H ≫ limMap (Functor.whiskerRight α H)
    exact limit.map_post (α := α) H
  · change H.map (sequentialProductMap α) ≫ productComparison H B =
      productComparison H A ≫ sequentialProductMap (Functor.whiskerRight α H)
    exact productComparison_naturality H α
  · change H.map (sequentialProductMap α) ≫ productComparison H B =
      productComparison H A ≫ sequentialProductMap (Functor.whiskerRight α H)
    exact productComparison_naturality H α

/-- Specified original product/kernel preservation earns the actual short-complex map Iso. -/
theorem shortComplexCoefficientMap_isIso (A : ℕᵒᵖ ⥤ C)
    [HasKernels C] [HasKernels D]
    [PreservesLimit (Discrete.functor (fun m : ℕ => A.obj (op m))) H]
    [PreservesLimit (parallelPair (sequentialDifference A) 0) H] :
    IsIso (shortComplexCoefficientMap H A) := by
  haveI : IsIso (shortComplexCoefficientMap H A).τ₁ := by
    change IsIso (limit.post A H)
    exact limitPost_isIso_of_preserved_roos_product_kernel H A
  haveI : IsIso (shortComplexCoefficientMap H A).τ₂ := by
    change IsIso (productComparison H A)
    exact productComparison_isIso H A
  haveI : IsIso (shortComplexCoefficientMap H A).τ₃ := by
    change IsIso (productComparison H A)
    exact productComparison_isIso H A
  exact ShortComplex.isIso_of_isIso (shortComplexCoefficientMap H A)

end SequentialRoos

end Generic

/-- The original native short complex is short exact for eventually epic module towers. -/
theorem moduleRoos_limitShortComplex_shortExact {R : Type uR} [Ring R]
    (A : ℕᵒᵖ ⥤ ModuleCat.{vR} R) (N : ℕ)
    (hA : ∀ m : ℕ, N ≤ m → Epi (A.map (homOfLE (Nat.le_succ m)).op)) :
    (sequentialLimitShortComplex A).ShortExact where
  mono_f := inferInstance
  epi_g := moduleRoos_difference_epi_eventually A N hA
  exact := sequentialLimitShortComplex_exact A

end CategoryTheory.Limits
