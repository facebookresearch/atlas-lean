/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monad.BinaryPowerPairingProperty

/-! # Changing coordinates in a compatibility square for pairings -/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC uD vD
open CategoryTheory

namespace CategoryTheory.Monad

set_option backward.isDefEq.respectTransparency.types false in
/-- Suppose that `J` applied to a pairing `m` corresponds to a pairing `n` (`hp`), that `β` and
`β'` are compatible with the maps induced by `a` and `b` (`hβ`), that `σmap` preserves
composition (`hσcomp`), and that `c` corresponds to `d` (`hc`). Then the pairings obtained from
`m` through `a`, `b`, `q` and from `n` through `rA`, `rB`, `rD` correspond to each other, with
`c` as the last map. -/
theorem binaryDegreePairing_coordinate_transport
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (J : C ⥤ D) (τ : C → C → C) (σ : D → D → D)
    (τmap : ∀ {A B A' B' : C}, (A ⟶ A') → (B ⟶ B') → (τ A B ⟶ τ A' B'))
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (hσcomp : ∀ {A B A' B' A'' B'' : D}
      (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B''),
      σmap f g ≫ σmap f' g' = σmap (f ≫ f') (g ≫ g'))
    {A B A' B' Q Q' : C} {M N R M' N' R' R'' Z : D}
    (a : A ≅ A') (b : B ≅ B') (q : Q ≅ Q')
    (β : J.obj (τ A B) ≅ σ (J.obj A) (J.obj B))
    (β' : J.obj (τ A' B') ≅ σ (J.obj A') (J.obj B'))
    (hβ : J.map (τmap a.hom b.hom) ≫ β'.hom = β.hom ≫ σmap (J.map a.hom) (J.map b.hom))
    (pA : J.obj A' ≅ M') (pB : J.obj B' ≅ N') (pQ : J.obj Q' ≅ R'')
    (rA : M ≅ M') (rB : N ≅ N') (rQ : R ≅ R'') (rD : R' ≅ Z)
    (c : R ⟶ R') (d : R'' ⟶ Z)
    (hc : c ≫ rD.hom = rQ.hom ≫ d)
    (m : τ A' B' ⟶ Q') (n : σ M' N' ⟶ Z)
    (hp : J.map m ≫ pQ.hom ≫ d = β'.hom ≫ σmap pA.hom pB.hom ≫ n) :
    J.map (τmap a.hom b.hom ≫ m ≫ q.inv) ≫
        (J.mapIso q ≪≫ pQ ≪≫ rQ.symm).hom ≫ c =
      β.hom ≫
        σmap (J.mapIso a ≪≫ pA ≪≫ rA.symm).hom
          (J.mapIso b ≪≫ pB ≪≫ rB.symm).hom ≫
        (σmap rA.hom rB.hom ≫ n ≫ rD.inv) := by
  apply (cancel_mono rD.hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [hc]
  simp only [Iso.inv_hom_id, Category.comp_id]
  have hQ : J.map (τmap a.hom b.hom ≫ m ≫ q.inv) ≫ J.map q.hom =
      J.map (τmap a.hom b.hom) ≫ J.map m := by
    rw [← J.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, J.map_comp]
  have hσ : σmap (J.map a.hom ≫ pA.hom ≫ rA.inv) (J.map b.hom ≫ pB.hom ≫ rB.inv) ≫
      σmap rA.hom rB.hom = σmap (J.map a.hom ≫ pA.hom) (J.map b.hom ≫ pB.hom) := by
    rw [hσcomp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = J.map (τmap a.hom b.hom) ≫ J.map m ≫ pQ.hom ≫ d := by
      rw [← Category.assoc (J.map (τmap a.hom b.hom ≫ m ≫ q.inv)), hQ]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = J.map (τmap a.hom b.hom) ≫ β'.hom ≫ σmap pA.hom pB.hom ≫ n := by
      rw [hp]
    _ = β.hom ≫ σmap (J.map a.hom) (J.map b.hom) ≫ σmap pA.hom pB.hom ≫ n := by
      rw [← Category.assoc (J.map (τmap a.hom b.hom)), hβ]
      simp only [Category.assoc]
    _ = β.hom ≫ σmap (J.map a.hom ≫ pA.hom) (J.map b.hom ≫ pB.hom) ≫ n := by
      rw [← Category.assoc (σmap (J.map a.hom) (J.map b.hom)), hσcomp]
    _ = _ := by
      rw [← Category.assoc (σmap (J.map a.hom ≫ pA.hom ≫ rA.inv)
        (J.map b.hom ≫ pB.hom ≫ rB.inv)), hσ]

end CategoryTheory.Monad
