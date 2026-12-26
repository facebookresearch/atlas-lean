/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monad.TensorCoordinateTransport
public import MathlibExt.CategoryTheory.Monad.OriginalPowerPairingProperty
public import MathlibExt.CategoryTheory.Monad.Coresolution


/-! # Pairings on monad coresolutions from pairings on monad powers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC uD vD
open CategoryTheory

namespace CategoryTheory.Monad

/-- The pairing on the degree-`n` terms of the coresolutions of `F` and `G` obtained from the
pairing `m (n + 1)` on monad powers through the isomorphisms `coresolutionObjIso`. -/
def coresolutionPairingFromPowers
    {C : Type uC} [Category.{vC} C] (T : Monad C) (τ : C → C → C)
    (τmap : ∀ {A B A' B' : C}, (A ⟶ A') → (B ⟶ B') → (τ A B ⟶ τ A' B'))
    (m : ∀ k F G, τ ((monadPow T k).obj F) ((monadPow T k).obj G) ⟶ (monadPow T k).obj (τ F G))
    (F G : C) (n : ℕ) :
    τ ((coresolution T F).obj (SimplexCategory.mk n)) ((coresolution T G).obj (SimplexCategory.mk n)) ⟶
      (coresolution T (τ F G)).obj (SimplexCategory.mk n) :=
  τmap (coresolutionObjIso T F n).hom (coresolutionObjIso T G n).hom ≫
    m (n + 1) F G ≫ (coresolutionObjIso T (τ F G) n).inv

/-- The isomorphism between `J` applied to the degree-`n` term of the coresolution of `F` and
the degree-`n` term of the coresolution of `J.obj F` obtained from `E (n + 1) F`. -/
def coresolutionTermFromPowers
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (T : Monad C) (S : Monad D) (J : C ⥤ D)
    (E : ∀ k F, J.obj ((monadPow T k).obj F) ≅ (monadPow S k).obj (J.obj F))
    (F : C) (n : ℕ) :
    J.obj ((coresolution T F).obj (SimplexCategory.mk n)) ≅
      (coresolution S (J.obj F)).obj (SimplexCategory.mk n) :=
  J.mapIso (coresolutionObjIso T F n) ≪≫ E (n + 1) F ≪≫
    (coresolutionObjIso S (J.obj F) n).symm

/-- Compatibility of the pairings on coresolutions with the functor `J`: for all `F`, `G` and
`d`, `J` applied to the pairing for `T`, followed by `coresolutionTermFromPowers` at `τ F G` and
the map induced by `β F G`, equals `β` followed by `coresolutionTermFromPowers` at `F` and `G`
and the pairing for `S`. -/
def binaryCoresolutionProperty
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (T : Monad C) (S : Monad D) (J : C ⥤ D)
    (τ : C → C → C) (σ : D → D → D)
    (τmap : ∀ {A B A' B' : C}, (A ⟶ A') → (B ⟶ B') → (τ A B ⟶ τ A' B'))
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (m : ∀ k F G, τ ((monadPow T k).obj F) ((monadPow T k).obj G) ⟶ (monadPow T k).obj (τ F G))
    (n : ∀ k A B, σ ((monadPow S k).obj A) ((monadPow S k).obj B) ⟶ (monadPow S k).obj (σ A B))
    (β : ∀ F G, J.obj (τ F G) ≅ σ (J.obj F) (J.obj G))
    (E : ∀ k F, J.obj ((monadPow T k).obj F) ≅ (monadPow S k).obj (J.obj F)) : Prop :=
  ∀ F G d,
    J.map (coresolutionPairingFromPowers T τ τmap m F G d) ≫
        (coresolutionTermFromPowers T S J E (τ F G) d).hom ≫
        ((coresolutionFunctor S).map (β F G).hom).app (SimplexCategory.mk d) =
      (β ((coresolution T F).obj (SimplexCategory.mk d))
        ((coresolution T G).obj (SimplexCategory.mk d))).hom ≫
        σmap (coresolutionTermFromPowers T S J E F d).hom
          (coresolutionTermFromPowers T S J E G d).hom ≫
        coresolutionPairingFromPowers S σ σmap n (J.obj F) (J.obj G) d

set_option backward.isDefEq.respectTransparency.types false in
/-- If `σmap` preserves composition (`hσcomp`), `β` is natural (`hβ`) and the pairings on monad
powers satisfy `binaryOriginalPowersProperty`, then the pairings on coresolutions satisfy
`binaryCoresolutionProperty`. -/
theorem binaryCoresolutionProperty_of_powers
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (T : Monad C) (S : Monad D) (J : C ⥤ D)
    (τ : C → C → C) (σ : D → D → D)
    (τmap : ∀ {A B A' B' : C}, (A ⟶ A') → (B ⟶ B') → (τ A B ⟶ τ A' B'))
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (hσcomp : ∀ {A B A' B' A'' B'' : D}
      (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B''),
      σmap f g ≫ σmap f' g' = σmap (f ≫ f') (g ≫ g'))
    (m : ∀ k F G, τ ((monadPow T k).obj F) ((monadPow T k).obj G) ⟶ (monadPow T k).obj (τ F G))
    (n : ∀ k A B, σ ((monadPow S k).obj A) ((monadPow S k).obj B) ⟶ (monadPow S k).obj (σ A B))
    (β : ∀ F G, J.obj (τ F G) ≅ σ (J.obj F) (J.obj G))
    (hβ : ∀ {F F' G G' : C} (f : F ⟶ F') (g : G ⟶ G'),
      J.map (τmap f g) ≫ (β F' G').hom = (β F G).hom ≫ σmap (J.map f) (J.map g))
    (E : ∀ k F, J.obj ((monadPow T k).obj F) ≅ (monadPow S k).obj (J.obj F))
    (h : binaryOriginalPowersProperty T S J τ σ σmap m n β E) :
    binaryCoresolutionProperty T S J τ σ τmap σmap m n β E := by
  intro F G d
  exact binaryDegreePairing_coordinate_transport J τ σ τmap σmap hσcomp
    (coresolutionObjIso T F d) (coresolutionObjIso T G d) (coresolutionObjIso T (τ F G) d)
    (β ((coresolution T F).obj (SimplexCategory.mk d)) ((coresolution T G).obj (SimplexCategory.mk d)))
    (β ((monadPow T (d + 1)).obj F) ((monadPow T (d + 1)).obj G))
    (hβ (coresolutionObjIso T F d).hom (coresolutionObjIso T G d).hom)
    (E (d + 1) F) (E (d + 1) G) (E (d + 1) (τ F G))
    (coresolutionObjIso S (J.obj F) d) (coresolutionObjIso S (J.obj G) d)
    (coresolutionObjIso S (J.obj (τ F G)) d) (coresolutionObjIso S (σ (J.obj F) (J.obj G)) d)
    (((coresolutionFunctor S).map (β F G).hom).app (SimplexCategory.mk d))
    ((monadPow S (d + 1)).map (β F G).hom)
    (coresolutionObjIso_naturality S (β F G).hom d)
    (m (d + 1) F G) (n (d + 1) (J.obj F) (J.obj G)) (h (d + 1) F G)

end CategoryTheory.Monad
