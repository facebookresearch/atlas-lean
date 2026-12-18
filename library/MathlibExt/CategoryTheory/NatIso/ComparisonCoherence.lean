/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, Avocado

module

public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Natural-isomorphism transport of comparison equations

Natural isomorphisms between functor families transfer normalization and composition equations
when the successive transformations commute with the comparisons. All source, indexing, and
target categories are arbitrary; the functor associators and comparison directions are explicit.

Compatible endpoint normalizations also identify the morphism square obtained by conjugating
through a second system of coordinates. The underlying cancellation uses the native
isomorphism identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.NatIso

/-- Let `F,H : A ⥤ D` be functors between arbitrary categories, `c : F ≅ H`, and
`e : L ≅ 𝟭 A`. Suppose `a : F ⟶ L ⋙ F` and `b : H ⟶ L ⋙ H` satisfy
`a ≫ L ◁ c.hom = c.hom ≫ b`. If `a ≫ e.hom ▷ F = 𝟙 F`, then
`b ≫ e.hom ▷ H = 𝟙 H`: normalization is preserved by the comparison. -/
theorem whiskered_identity_of_commSq {A D : Type*} [Category A] [Category D]
    {F H : A ⥤ D} (c : F ≅ H) (L : A ⥤ A) (e : L ≅ 𝟭 A)
    (a : F ⟶ L ⋙ F) (b : H ⟶ L ⋙ H)
    (hc : a ≫ Functor.whiskerLeft L c.hom = c.hom ≫ b)
    (ha : a ≫ Functor.whiskerRight e.hom F = 𝟙 F) :
    b ≫ Functor.whiskerRight e.hom H = 𝟙 H := by
  apply (cancel_epi c.hom).mp
  have hn := Functor.whiskerLeft_comp_whiskerRight e.hom c.hom
  calc
    _ = (c.hom ≫ b) ≫ Functor.whiskerRight e.hom H := (Category.assoc _ _ _).symm
    _ = a ≫ Functor.whiskerLeft L c.hom ≫ Functor.whiskerRight e.hom H := by rw [← hc,
      Category.assoc]
    _ = a ≫ Functor.whiskerRight e.hom F ≫ c.hom := by
      rw [hn]
      rfl
    _ = _ := by rw [← Category.assoc, ha, Category.id_comp, Category.comp_id]

/-- Let `FA,FB,FC` and `HA,HB,HC` be functor families into an arbitrary category `D`,
compared by natural isomorphisms `cA,cB,cC`. For `L₁ : A ⥤ B`, `L₂ : B ⥤ C`, and
`e : L₁ ⋙ L₂ ≅ L`, suppose these comparisons intertwine the successive transformations
`a₁,a₂` with `b₁,b₂` and the composite `a` with `b`. The equation
`a₁ ≫ L₁ ◁ a₂ ≫ (α_ FC).inv ≫ e.hom ▷ FC = a` then implies the corresponding
equation for `b₁,b₂,b`, with the associator and final comparison in the same directions. -/
theorem whiskered_composition_of_commSq
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {FA HA : A ⥤ D} {FB HB : B ⥤ D} {FC HC : C ⥤ D}
    (cA : FA ≅ HA) (cB : FB ≅ HB) (cC : FC ≅ HC)
    (L₁ : A ⥤ B) (L₂ : B ⥤ C) (L : A ⥤ C) (e : L₁ ⋙ L₂ ≅ L)
    (a₁ : FA ⟶ L₁ ⋙ FB) (b₁ : HA ⟶ L₁ ⋙ HB)
    (a₂ : FB ⟶ L₂ ⋙ FC) (b₂ : HB ⟶ L₂ ⋙ HC)
    (a : FA ⟶ L ⋙ FC) (b : HA ⟶ L ⋙ HC)
    (h₁ : a₁ ≫ Functor.whiskerLeft L₁ cB.hom = cA.hom ≫ b₁)
    (h₂ : a₂ ≫ Functor.whiskerLeft L₂ cC.hom = cB.hom ≫ b₂)
    (h : a ≫ Functor.whiskerLeft L cC.hom = cA.hom ≫ b)
    (ha : a₁ ≫ Functor.whiskerLeft L₁ a₂ ≫
      (Functor.associator L₁ L₂ FC).inv ≫ Functor.whiskerRight e.hom FC = a) :
    b₁ ≫ Functor.whiskerLeft L₁ b₂ ≫
      (Functor.associator L₁ L₂ HC).inv ≫ Functor.whiskerRight e.hom HC = b := by
  apply NatTrans.ext
  funext Q
  apply (cancel_epi (cA.hom.app Q)).mp
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp]
  change cA.hom.app Q ≫ (b₁.app Q ≫ b₂.app (L₁.obj Q) ≫ HC.map (e.hom.app Q)) =
    cA.hom.app Q ≫ b.app Q
  have h₁Q := congrArg (fun f => f.app Q) h₁
  change a₁.app Q ≫ cB.hom.app (L₁.obj Q) = cA.hom.app Q ≫ b₁.app Q at h₁Q
  have h₂Q := congrArg (fun f => f.app (L₁.obj Q)) h₂
  change a₂.app (L₁.obj Q) ≫ cC.hom.app (L₂.obj (L₁.obj Q)) =
    cB.hom.app (L₁.obj Q) ≫ b₂.app (L₁.obj Q) at h₂Q
  have hQ := congrArg (fun f => f.app Q) h
  change a.app Q ≫ cC.hom.app (L.obj Q) = cA.hom.app Q ≫ b.app Q at hQ
  have haQ := congrArg (fun f => f.app Q) ha
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp] at haQ
  have haQ' : (a₁.app Q ≫ a₂.app (L₁.obj Q)) ≫ FC.map (e.hom.app Q) = a.app Q :=
    (Category.assoc _ _ _).trans haQ
  have hn := cC.hom.naturality (e.hom.app Q)
  change FC.map (e.hom.app Q) ≫ cC.hom.app (L.obj Q) =
    cC.hom.app (L₂.obj (L₁.obj Q)) ≫ HC.map (e.hom.app Q) at hn
  calc
    _ = ((cA.hom.app Q ≫ b₁.app Q) ≫ b₂.app (L₁.obj Q)) ≫ HC.map (e.hom.app Q) := by
      simp only [Category.assoc]
    _ = a₁.app Q ≫ cB.hom.app (L₁.obj Q) ≫ b₂.app (L₁.obj Q) ≫ HC.map (e.hom.app Q) := by
      simpa only [Category.assoc] using congrArg
        (fun z => (z ≫ b₂.app (L₁.obj Q)) ≫ HC.map (e.hom.app Q)) h₁Q.symm
    _ = a₁.app Q ≫ (a₂.app (L₁.obj Q) ≫ cC.hom.app (L₂.obj (L₁.obj Q))) ≫ HC.map (e.hom.app Q) := by
      simpa only [Category.assoc] using congrArg
        (fun z => a₁.app Q ≫ z ≫ HC.map (e.hom.app Q)) h₂Q.symm
    _ = (a₁.app Q ≫ a₂.app (L₁.obj Q)) ≫
        (FC.map (e.hom.app Q) ≫ cC.hom.app (L.obj Q)) := by
      simpa only [Category.assoc] using congrArg
        (fun z => (a₁.app Q ≫ a₂.app (L₁.obj Q)) ≫ z) hn.symm
    _ = a.app Q ≫ cC.hom.app (L.obj Q) := by rw [← Category.assoc, haQ']
    _ = _ := hQ


end CategoryTheory.NatIso

namespace CategoryTheory.Iso

/-- Two normalized coordinate systems give the same morphism square.

Compatible endpoint normalizations and two squares through a common target map give the
conjugated comparison square. -/
theorem normalized_conjugate_square {C : Type*} [Category C]
    {X Y A B V W I J : C}
    (e : X ≅ A) (f : Y ≅ B) (zX : X ≅ V) (zY : Y ≅ W)
    (g : V ≅ I) (h : W ≅ J) (nA : A ≅ I) (nB : B ≅ J)
    (a : V ⟶ W) (b : A ⟶ B) (r : I ⟶ J)
    (hc : e.hom ≫ nA.hom = zX.hom ≫ g.hom)
    (hd : f.hom ≫ nB.hom = zY.hom ≫ h.hom)
    (hb : b ≫ nB.hom = nA.hom ≫ r)
    (ha : a ≫ h.hom = g.hom ≫ r) :
    (e.hom ≫ b ≫ f.inv) ≫ zY.hom = zX.hom ≫ a := by
  apply (cancel_mono h.hom).mp
  have hi : f.inv ≫ (zY.hom ≫ h.hom) = nB.hom :=
    (Iso.inv_comp_eq f).mpr hd.symm
  calc
    _ = e.hom ≫ b ≫ (f.inv ≫ (zY.hom ≫ h.hom)) := by simp only [Category.assoc]
    _ = e.hom ≫ b ≫ nB.hom := congrArg (fun a => e.hom ≫ b ≫ a) hi
    _ = e.hom ≫ (nA.hom ≫ r) := by rw [hb]
    _ = (zX.hom ≫ g.hom) ≫ r := by rw [← Category.assoc, hc]
    _ = _ := by rw [Category.assoc, ← ha]; exact (Category.assoc _ _ _).symm


end CategoryTheory.Iso
