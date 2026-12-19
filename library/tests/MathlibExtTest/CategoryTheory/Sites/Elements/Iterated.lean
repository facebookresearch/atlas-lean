/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.Elements.Iterated

/-!
# Clients of the iterated site of elements

The clients use presheaves on an arbitrary site with independent universes, read the actual
element and fiber value of the image of an element, check the identity unit, the identity
underlying arrows of the counit and both triangles, and transport sheaves with values in an
arbitrary category. The last clients apply the comparison to a map of sheaves through the sheaf
slice equivalence.
-/

set_option autoImplicit false

open CategoryTheory Opposite Functor.Elements

universe w v u u₁ v₁

namespace ElementsIteratedTests

variable {C : Type u} [Category.{v} C] {A B : Cᵒᵖ ⥤ Type w} (p : B ⟶ A)

-- An element `b` goes to the element `⟨b, rfl⟩` of the fiber over `(X, p b)`.
example (U : B.Elementsᵒᵖ) :
    (iteratedEquiv p).functor.obj U =
      op (((overEquivPresheaf A).functor.obj (Over.mk p)).elementsMk
        (op (op (A.elementsMk U.unop.obj (p.app U.unop.obj U.unop.val)))) ⟨U.unop.val, rfl⟩) :=
  iteratedEquiv_functor_obj p U

example (U : B.Elementsᵒᵖ) :
    ((iteratedEquiv p).functor.obj U).unop.obj.unop.unop.val = p.app U.unop.obj U.unop.val :=
  rfl

example (U : B.Elementsᵒᵖ) : ((iteratedEquiv p).functor.obj U).unop.val.1 = U.unop.val :=
  rfl

example (U : ((overEquivPresheaf A).functor.obj (Over.mk p)).Elementsᵒᵖ) :
    (iteratedEquiv p).inverse.obj U = op (B.elementsMk U.unop.obj.unop.unop.obj U.unop.val.1) :=
  iteratedEquiv_inverse_obj p U

-- Arrows keep their underlying arrows of `C`.
example {U V : B.Elementsᵒᵖ} (g : V ⟶ U) :
    ((iteratedEquiv p).functor.map g).unop.hom.unop.unop.hom = g.unop.hom :=
  rfl

example : (iteratedEquiv p).inverse ⋙ (π B).leftOp =
    (π ((overEquivPresheaf A).functor.obj (Over.mk p))).leftOp ⋙ (π A).leftOp :=
  iteratedEquiv_inverse_comp_π p

-- The unit is the identity and the counit has identity underlying arrows.
example (U : B.Elementsᵒᵖ) : (iteratedEquiv p).unitIso.hom.app U = 𝟙 U :=
  rfl

example (U : B.Elementsᵒᵖ) : (iteratedEquiv p).unitIso.inv.app U = 𝟙 U :=
  rfl

example (U : ((overEquivPresheaf A).functor.obj (Over.mk p)).Elementsᵒᵖ) :
    ((iteratedEquiv p).counitIso.hom.app U).unop.hom.unop.unop.hom = 𝟙 _ :=
  rfl

example (U : ((overEquivPresheaf A).functor.obj (Over.mk p)).Elementsᵒᵖ) :
    ((iteratedEquiv p).counitIso.inv.app U).unop.hom.unop.unop.hom = 𝟙 _ :=
  rfl

-- The counit at `U` lands in the element `⟨U.unop.val.1, rfl⟩` over `(X, p.app X U.unop.val.1)`.
example (U : ((overEquivPresheaf A).functor.obj (Over.mk p)).Elementsᵒᵖ) :
    ((iteratedEquiv p).inverse ⋙ (iteratedEquiv p).functor).obj U =
      op (((overEquivPresheaf A).functor.obj (Over.mk p)).elementsMk
        (op (op (A.elementsMk U.unop.obj.unop.unop.obj (p.app _ U.unop.val.1))))
        ⟨U.unop.val.1, rfl⟩) :=
  rfl

example (U : B.Elementsᵒᵖ) :
    (iteratedEquiv p).functor.map ((iteratedEquiv p).unitIso.hom.app U) ≫
      (iteratedEquiv p).counitIso.hom.app ((iteratedEquiv p).functor.obj U) = 𝟙 _ :=
  (iteratedEquiv p).functor_unit_comp U

example (U : ((overEquivPresheaf A).functor.obj (Over.mk p)).Elementsᵒᵖ) :
    (iteratedEquiv p).unitIso.hom.app ((iteratedEquiv p).inverse.obj U) ≫
      (iteratedEquiv p).inverse.map ((iteratedEquiv p).counitIso.hom.app U) = 𝟙 _ :=
  (iteratedEquiv p).unit_inverse_comp U

variable (J : GrothendieckTopology C)

-- Covering sieves of the iterated site are those whose image covers in the site of `B`.
example {U : ((overEquivPresheaf A).functor.obj (Over.mk p)).Elementsᵒᵖ} (S : Sieve U) :
    S.functorPushforward (iteratedEquiv p).inverse ∈ J.elements B _ ↔
      S ∈ (J.elements A).elements ((overEquivPresheaf A).functor.obj (Over.mk p)) U :=
  iteratedEquiv_inverse_functorPushforward_mem_iff p J S

-- Sheaves with values in any category are identified.
example (V : Type u₁) [Category.{v₁} V] :
    Sheaf (J.elements B) V ≌
      Sheaf ((J.elements A).elements ((overEquivPresheaf A).functor.obj (Over.mk p))) V :=
  (iteratedEquiv p).sheafCongr (J.elements B)
    ((J.elements A).elements ((overEquivPresheaf A).functor.obj (Over.mk p))) V

example (V : Type u₁) [Category.{v₁} V] (F : Sheaf (J.elements B) V) (U : B.Elementsᵒᵖ) :
    ((((iteratedEquiv p).sheafCongr (J.elements B)
      ((J.elements A).elements ((overEquivPresheaf A).functor.obj (Over.mk p))) V).inverse.obj
        (((iteratedEquiv p).sheafCongr (J.elements B)
          ((J.elements A).elements ((overEquivPresheaf A).functor.obj (Over.mk p)))
            V).functor.obj F)).obj.obj (op U)) = F.obj.obj (op U) :=
  rfl

-- For a map of sheaves, the relative fiber presheaf is the image under the sheaf slice
-- equivalence.
example (A B : Sheaf J (Type w)) (p : B ⟶ A) :
    ((Sheaf.overEquivElements A).functor.obj (Over.mk p)).obj =
      (overEquivPresheaf A.obj).functor.obj (Over.mk p.hom) :=
  rfl

example (A B : Sheaf J (Type w)) (p : B ⟶ A) (V : Type u₁) [Category.{v₁} V] :
    Sheaf (J.elements B.obj) V ≌
      Sheaf ((J.elements A.obj).elements ((overEquivPresheaf A.obj).functor.obj
        (Over.mk p.hom))) V :=
  (iteratedEquiv p.hom).sheafCongr _ _ V

end ElementsIteratedTests
