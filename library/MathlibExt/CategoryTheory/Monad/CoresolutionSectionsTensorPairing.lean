/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monad.CoresolutionTensorPairing
public import MathlibExt.CategoryTheory.Monad.SectionsTensorTransport


/-! # Pairings on the values of a functor on monad coresolutions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC uD vD uE vE
open CategoryTheory MonoidalCategory

namespace CategoryTheory.Monad

/-- The degree-`d` pairing on the values of a functor `I` on the coresolutions of `A` and `B`:
the pairing `μI` followed by `I` applied to `coresolutionPairingFromPowers`. -/
def sectionsPairingFromPowers
    {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E] [MonoidalCategory E]
    (S : Monad D) (I : D ⥤ E) (σ : D → D → D)
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (n : ∀ k A B, σ ((monadPow S k).obj A) ((monadPow S k).obj B) ⟶ (monadPow S k).obj (σ A B))
    (μI : ∀ A B, I.obj A ⊗ I.obj B ⟶ I.obj (σ A B)) (A B : D) (d : ℕ) :
    I.obj ((coresolution S A).obj (SimplexCategory.mk d)) ⊗
      I.obj ((coresolution S B).obj (SimplexCategory.mk d)) ⟶
      I.obj ((coresolution S (σ A B)).obj (SimplexCategory.mk d)) :=
  μI _ _ ≫ I.map (coresolutionPairingFromPowers S σ σmap n A B d)

/-- The isomorphism in degree `d` between `Γ` applied to the coresolution of `F` and `I` applied
to the coresolution of `J.obj F`, obtained from `γ : Γ ≅ J ⋙ I` and
`coresolutionTermFromPowers`. -/
def sectionsTermFromPowers
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E]
    (T : Monad C) (S : Monad D) (J : C ⥤ D) (Γ : C ⥤ E) (I : D ⥤ E)
    (γ : Γ ≅ J ⋙ I)
    (Epow : ∀ k F, J.obj ((monadPow T k).obj F) ≅ (monadPow S k).obj (J.obj F))
    (F : C) (d : ℕ) :
    Γ.obj ((coresolution T F).obj (SimplexCategory.mk d)) ≅
      I.obj ((coresolution S (J.obj F)).obj (SimplexCategory.mk d)) :=
  γ.app _ ≪≫ I.mapIso (coresolutionTermFromPowers T S J Epow F d)

/-- Compatibility of the pairings on the values of `Γ` and `I` with the isomorphisms
`sectionsTermFromPowers`: for all `F`, `G` and `d`, the tensor product of the isomorphisms at
`F` and `G` followed by the pairing for `S` equals the pairing for `T` followed by the
isomorphism at `τ F G` and the map induced by `β F G`. -/
def binarySectionsProperty
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E] [MonoidalCategory E]
    (T : Monad C) (S : Monad D) (J : C ⥤ D) (Γ : C ⥤ E) (I : D ⥤ E)
    (τ : C → C → C) (σ : D → D → D)
    (τmap : ∀ {A B A' B' : C}, (A ⟶ A') → (B ⟶ B') → (τ A B ⟶ τ A' B'))
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (m : ∀ k F G, τ ((monadPow T k).obj F) ((monadPow T k).obj G) ⟶ (monadPow T k).obj (τ F G))
    (n : ∀ k A B, σ ((monadPow S k).obj A) ((monadPow S k).obj B) ⟶ (monadPow S k).obj (σ A B))
    (μΓ : ∀ F G, Γ.obj F ⊗ Γ.obj G ⟶ Γ.obj (τ F G))
    (μI : ∀ A B, I.obj A ⊗ I.obj B ⟶ I.obj (σ A B))
    (γ : Γ ≅ J ⋙ I)
    (β : ∀ F G, J.obj (τ F G) ≅ σ (J.obj F) (J.obj G))
    (Epow : ∀ k F, J.obj ((monadPow T k).obj F) ≅ (monadPow S k).obj (J.obj F)) : Prop :=
  ∀ F G d,
    ((sectionsTermFromPowers T S J Γ I γ Epow F d).hom ⊗ₘ
        (sectionsTermFromPowers T S J Γ I γ Epow G d).hom) ≫
      sectionsPairingFromPowers S I σ σmap n μI (J.obj F) (J.obj G) d =
    μΓ ((coresolution T F).obj (SimplexCategory.mk d))
        ((coresolution T G).obj (SimplexCategory.mk d)) ≫
      Γ.map (coresolutionPairingFromPowers T τ τmap m F G d) ≫
      (sectionsTermFromPowers T S J Γ I γ Epow (τ F G) d).hom ≫
      I.map (((coresolutionFunctor S).map (β F G).hom).app (SimplexCategory.mk d))

set_option backward.isDefEq.respectTransparency.types false in
/-- If `μΓ` and `μI` are compatible through `γ` and `β` (`hΓ`), `μI` is natural with respect to
`σmap` (`hI`), and `binaryCoresolutionProperty` holds, then `binarySectionsProperty` holds. -/
theorem binarySectionsProperty_of_coresolution
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E] [MonoidalCategory E]
    (T : Monad C) (S : Monad D) (J : C ⥤ D) (Γ : C ⥤ E) (I : D ⥤ E)
    (τ : C → C → C) (σ : D → D → D)
    (τmap : ∀ {A B A' B' : C}, (A ⟶ A') → (B ⟶ B') → (τ A B ⟶ τ A' B'))
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (m : ∀ k F G, τ ((monadPow T k).obj F) ((monadPow T k).obj G) ⟶ (monadPow T k).obj (τ F G))
    (n : ∀ k A B, σ ((monadPow S k).obj A) ((monadPow S k).obj B) ⟶ (monadPow S k).obj (σ A B))
    (μΓ : ∀ F G, Γ.obj F ⊗ Γ.obj G ⟶ Γ.obj (τ F G))
    (μI : ∀ A B, I.obj A ⊗ I.obj B ⟶ I.obj (σ A B))
    (γ : Γ ≅ J ⋙ I)
    (β : ∀ F G, J.obj (τ F G) ≅ σ (J.obj F) (J.obj G))
    (Epow : ∀ k F, J.obj ((monadPow T k).obj F) ≅ (monadPow S k).obj (J.obj F))
    (hΓ : ∀ F G, μΓ F G ≫ γ.hom.app (τ F G) ≫ I.map (β F G).hom =
      (γ.hom.app F ⊗ₘ γ.hom.app G) ≫ μI (J.obj F) (J.obj G))
    (hI : ∀ {A B A' B' : D} (f : A ⟶ A') (g : B ⟶ B'),
      (I.map f ⊗ₘ I.map g) ≫ μI A' B' = μI A B ≫ I.map (σmap f g))
    (h : binaryCoresolutionProperty T S J τ σ τmap σmap m n β Epow) :
    binarySectionsProperty T S J Γ I τ σ τmap σmap m n μΓ μI γ β Epow := by
  intro F G d
  let v := ((coresolutionFunctor S).mapIso (β F G)).app (SimplexCategory.mk d)
  let c := coresolutionTermFromPowers T S J Epow (τ F G) d ≪≫ v
  have hc : J.map (coresolutionPairingFromPowers T τ τmap m F G d) ≫ c.hom =
      (β ((coresolution T F).obj (SimplexCategory.mk d)) ((coresolution T G).obj (SimplexCategory.mk d))).hom ≫
        σmap (coresolutionTermFromPowers T S J Epow F d).hom
          (coresolutionTermFromPowers T S J Epow G d).hom ≫
        coresolutionPairingFromPowers S σ σmap n (J.obj F) (J.obj G) d := h F G d
  have hs := binaryPairing_sections_transport J Γ I τ σ σmap γ β μΓ μI hΓ hI
    (coresolutionTermFromPowers T S J Epow F d) (coresolutionTermFromPowers T S J Epow G d)
    c (coresolutionPairingFromPowers T τ τmap m F G d)
    (coresolutionPairingFromPowers S σ σmap n (J.obj F) (J.obj G) d) hc
  exact hs.symm.trans (by
    change μΓ ((coresolution T F).obj (SimplexCategory.mk d))
        ((coresolution T G).obj (SimplexCategory.mk d)) ≫
        Γ.map (coresolutionPairingFromPowers T τ τmap m F G d) ≫
        (γ.hom.app ((coresolution T (τ F G)).obj (SimplexCategory.mk d)) ≫
          I.map ((coresolutionTermFromPowers T S J Epow (τ F G) d).hom ≫ v.hom)) = _
    rw [I.map_comp]
    simp only [sectionsTermFromPowers, Iso.trans_hom, Functor.mapIso_hom,
      Iso.app_hom, v, Category.assoc])


end CategoryTheory.Monad
