/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingRepresentable

/-!
Consumer checks for represented ring presheaves. The represented object carries no prior ring
structure; the scalar ring need not commute, and the presheaf value universe is independent of
the category universes. The Yoneda presheaf of a ring object with its identity representation
recovers the original operations.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj AddMonObj RingObj CommRingObj

universe w v u

namespace RingRepresentableTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Represented

variable (R : C) (F : Cᵒᵖ ⥤ RingCat.{w}) (α : (F ⋙ forget RingCat).RepresentableBy R)

example {X : C} (a b : X ⟶ R) :
    letI := RingObj.ofRepresentableBy R F α
    α.homEquiv' (a * b) = α.homEquiv' a * α.homEquiv' b ∧
      α.homEquiv' (a + b) = α.homEquiv' a + α.homEquiv' b :=
  ⟨RingObj.homEquiv_mul R F α a b, RingObj.homEquiv_add R F α a b⟩

example (X : C) :
    letI := RingObj.ofRepresentableBy R F α
    α.homEquiv' (1 : X ⟶ R) = 1 := RingObj.homEquiv_one R F α X

example (X : C) (a : X ⟶ R) (y : F.obj (op X)) :
    letI := RingObj.ofRepresentableBy R F α
    RingObj.homRingEquiv R F α X a = α.homEquiv' a ∧
      (RingObj.homRingEquiv R F α X).symm y = α.homEquiv'.symm y :=
  ⟨rfl, rfl⟩

example (F' : Cᵒᵖ ⥤ RingCat.{v}) (α' : (F' ⋙ forget RingCat).RepresentableBy R) (X : Cᵒᵖ)
    (a : X.unop ⟶ R) (y : F'.obj X) :
    letI := RingObj.ofRepresentableBy R F' α'
    (RingObj.yonedaIso R F' α').hom.app X a = α'.homEquiv' a ∧
      (RingObj.yonedaIso R F' α').inv.app X y = α'.homEquiv'.symm y :=
  ⟨rfl, rfl⟩

example (G : Cᵒᵖ ⥤ CommRingCat.{w}) (β : (G ⋙ forget CommRingCat).RepresentableBy R) {X : C}
    (a b : X ⟶ R) :
    letI := CommRingObj.ofRepresentableBy R G β
    a * b = b * a := by
  let := CommRingObj.ofRepresentableBy R G β
  exact mul_comm a b

example (G : Cᵒᵖ ⥤ CommRingCat.{w}) (β : (G ⋙ forget CommRingCat).RepresentableBy R) :
    (CommRingObj.catOfRepresentableBy R G β).X = R :=
  CommRingObj.catOfRepresentableBy_X R G β

example (G : Cᵒᵖ ⥤ CommRingCat.{v}) (β : (G ⋙ forget CommRingCat).RepresentableBy R) (X : Cᵒᵖ)
    (a : X.unop ⟶ R) (y : G.obj X) :
    letI := CommRingObj.ofRepresentableBy R G β
    (CommRingObj.yonedaIso R G β).hom.app X a = β.homEquiv' a ∧
      (CommRingObj.yonedaIso R G β).inv.app X y = β.homEquiv'.symm y := ⟨rfl, rfl⟩

end Represented

section Yoneda

variable (R : C) [RingObj R]

/-- The identity representation of the ring-valued Yoneda presheaf. -/
def yonedaRep : (yonedaRingObj R ⋙ forget RingCat).RepresentableBy R where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

/-- The represented multiplication and addition of the Yoneda presheaf are the original ones. -/
example : (RingObj.ofRepresentableBy R (yonedaRingObj R) (yonedaRep R)).toMonObj.mul = μ[R] ∧
    (RingObj.ofRepresentableBy R (yonedaRingObj R) (yonedaRep R)).toAddMonObj.add = σ[R] := by
  constructor
  · change lift (fst R R) (snd R R) ≫ μ[R] = μ[R]
    rw [lift_fst_snd, Category.id_comp]
  · change lift (fst R R) (snd R R) ≫ σ[R] = σ[R]
    rw [lift_fst_snd, Category.id_comp]

end Yoneda

end RingRepresentableTest
