/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KInjective.ProductClosure
public import MathlibExt.Algebra.Homology.HomotopyCategory.ProductFan
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Products of K-injective models in the derived category

A product of K-injective complexes is K-injective. The homotopy category
product fan therefore descends to a product fan in the derived category:
localization is bijective on morphisms into each factor and the product vertex.
-/

@[expose] public noncomputable section

namespace DerivedCategory

open CategoryTheory CategoryTheory.Limits

universe u v w wC

variable {C : Type u} [Category.{v} C] [Abelian C] [HasProducts.{w} C]
  [HasDerivedCategory.{wC} C] {α : Type w} (K : α → CochainComplex C ℤ)
  [∀ a, (K a).IsKInjective]

local notation "Q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)

/-- The complex product fan descends to the derived category when its factors
are K-injective. -/
def isLimit_kInjectiveProductFan {P : CochainComplex C ℤ}
    (π : ∀ a, P ⟶ K a) (hp : IsLimit (Fan.mk P π)) :
    IsLimit (Fan.mk (Qh.obj (Q.obj P)) (fun a => Qh.map (Q.map (π a)))) := by
  letI : P.IsKInjective := CochainComplex.isKInjective_of_productFan K π hp
  let hH := HomotopyCategory.isLimit_quotientProductFan K π hp
  apply IsLimit.ofExistsUnique
  intro s
  let A := Qh.objPreimage s.pt
  let e : Qh.obj A ≅ s.pt := Qh.objObjPreimageIso s.pt
  let f (a : α) : A ⟶ Q.obj (K a) :=
    Classical.choose ((CochainComplex.IsKInjective.Qh_map_bijective A (K a)).surjective
      (e.hom ≫ s.proj a))
  have hf (a : α) : Qh.map (f a) = e.hom ≫ s.proj a :=
    Classical.choose_spec ((CochainComplex.IsKInjective.Qh_map_bijective A (K a)).surjective
      (e.hom ≫ s.proj a))
  let g : A ⟶ Q.obj P := Fan.IsLimit.lift hH f
  have hg (a : α) : g ≫ Q.map (π a) = f a := Fan.IsLimit.fac hH f a
  refine ⟨e.inv ≫ Qh.map g, ?_, ?_⟩
  · rintro ⟨a⟩
    change (e.inv ≫ Qh.map g) ≫ Qh.map (Q.map (π a)) = s.proj a
    rw [Category.assoc, ← Qh.map_comp, hg, hf, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  · intro m hm
    have hma (a : α) : m ≫ Qh.map (Q.map (π a)) = s.proj a := hm ⟨a⟩
    obtain ⟨v, hv⟩ := (CochainComplex.IsKInjective.Qh_map_bijective A P).surjective
      (e.hom ≫ m)
    have hcomponent (a : α) : v ≫ Q.map (π a) = f a := by
      apply (CochainComplex.IsKInjective.Qh_map_bijective A (K a)).injective
      rw [Qh.map_comp, hv, Category.assoc, hma, hf]
    have hvg : v = g := Fan.IsLimit.hom_ext hH v g
      (fun a => (hcomponent a).trans (hg a).symm)
    rw [hvg] at hv
    calc
      m = e.inv ≫ (e.hom ≫ m) := by
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = e.inv ≫ Qh.map g := by rw [← hv]

/-- The chosen product of K-injective complexes represents their product
after homotopy localization. -/
def isLimit_kInjectiveNativeProduct :
    IsLimit (Fan.mk (Qh.obj (Q.obj (∏ᶜ K)))
      (fun a => Qh.map (Q.map (Pi.π K a)))) :=
  isLimit_kInjectiveProductFan K (Pi.π K) (limit.isLimit (Discrete.functor K))

end DerivedCategory
