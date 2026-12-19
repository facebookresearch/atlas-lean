/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module
public import MathlibExt.CategoryTheory.Functor.BifunctorTransport
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 512
noncomputable section
universe uC vC uY vY uD vD
open CategoryTheory Opposite
namespace MathlibExtTest.BifunctorTransport
open CategoryTheory.Functor.BifunctorTransport
variable {C : Type uC} [Category.{vC} C] {Y : Type uY} [Category.{vY} Y]
  {D : Type uD} [Category.{vD} D]
  (F : Cᵒᵖ ⥤ Y ⥤ D) (E : C → Y → D)
  (e : E = fun A T => (F.obj (op A)).obj T)
  (s : ∀ A B : C, (A ⟶ B) → ∀ T : Y, E B T ⟶ E A T)
  (t : ∀ (A : C) (T U : Y), (T ⟶ U) → (E A T ⟶ E A U))
  (hs : HEq s (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T))
  (ht : HEq t (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p))
example : Cᵒᵖ ⥤ Y ⥤ D := ofMaps F E e s t hs ht
example : ofMaps F E e s t hs ht = F := ofMaps_eq F E e s t hs ht
example (A : C) (T : Y) : s A A (𝟙 A) T = 𝟙 (E A T) := source_id F E e s hs A T
example {A B M : C} (f : A ⟶ M) (g : M ⟶ B) (T : Y) :
    s A B (f ≫ g) T = s M B g T ≫ s A M f T := source_comp F E e s hs f g T
example (A : C) (T : Y) : t A T T (𝟙 T) = 𝟙 (E A T) := target_id F E e t ht A T
example (A : C) {T U Z : Y} (f : T ⟶ U) (g : U ⟶ Z) :
    t A T Z (f ≫ g) = t A T U f ≫ t A U Z g := target_comp F E e t ht A f g
example {A B : C} {T U : Y} (f : A ⟶ B) (g : T ⟶ U) :
    t B T U g ≫ s A B f U = s A B f T ≫ t A T U g := source_target F E e s t hs ht f g
end MathlibExtTest.BifunctorTransport
