/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monad.CoresolutionSectionsTensorPairing
public import MathlibExt.AlgebraicTopology.SimplicialObject.CosimplicialCupAssociativity
public import MathlibExt.Algebra.Category.Grp.Monoidal
public import Mathlib.Algebra.Category.Grp.Basic

/-! # Alexander–Whitney compatibility of pairings on sections of monad coresolutions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC uD vD s
open CategoryTheory MonoidalCategory AlgebraicTopology

namespace CategoryTheory.Monad

set_option backward.isDefEq.respectTransparency.types false in
/-- Assume `binarySectionsProperty`. Let `a`, `b` and `c` be coface comparisons whose components
are the isomorphisms `sectionsTermFromPowers` at `F`, `G` and `τ F G`, the last one followed by
the map induced by `β F G`. Then, for all `p` and `q`, the Alexander–Whitney pairing of the
sections pairing for `T`, followed by `c`, equals `a ⊗ b` followed by the Alexander–Whitney
pairing of the sections pairing for `S`. -/
theorem binarySections_aw
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (T : Monad C) (S : Monad D) (J : C ⥤ D)
    (Γ : C ⥤ AddCommGrpCat.{s}) (I : D ⥤ AddCommGrpCat.{s})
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
    (h : binarySectionsProperty T S J Γ I τ σ τmap σmap m n μΓ μI γ β Epow)
    (F G : C)
    (a : CosimplicialCup.CofaceComparison (coresolution T F ⋙ Γ) (coresolution S (J.obj F) ⋙ I))
    (b : CosimplicialCup.CofaceComparison (coresolution T G ⋙ Γ) (coresolution S (J.obj G) ⋙ I))
    (c : CosimplicialCup.CofaceComparison (coresolution T (τ F G) ⋙ Γ)
      (coresolution S (σ (J.obj F) (J.obj G)) ⋙ I))
    (ha : ∀ d, a.app d = (sectionsTermFromPowers T S J Γ I γ Epow F d).hom)
    (hb : ∀ d, b.app d = (sectionsTermFromPowers T S J Γ I γ Epow G d).hom)
    (hc : ∀ d, c.app d = (sectionsTermFromPowers T S J Γ I γ Epow (τ F G) d).hom ≫
      I.map (((coresolutionFunctor S).map (β F G).hom).app (SimplexCategory.mk d)))
    (p q : ℕ) :
    CosimplicialCup.awPair (coresolution T F ⋙ Γ) (coresolution T G ⋙ Γ)
        (coresolution T (τ F G) ⋙ Γ)
        (fun d => μΓ _ _ ≫ Γ.map (coresolutionPairingFromPowers T τ τmap m F G d))
        p q (p + q) rfl ≫ c.app (p + q) =
      (a.app p ⊗ₘ b.app q) ≫
        CosimplicialCup.awPair (coresolution S (J.obj F) ⋙ I) (coresolution S (J.obj G) ⋙ I)
          (coresolution S (σ (J.obj F) (J.obj G)) ⋙ I)
          (sectionsPairingFromPowers S I σ σmap n μI (J.obj F) (J.obj G))
          p q (p + q) rfl := by
  apply (CosimplicialCup.awPair_cofaceComparison a b c
    (fun d => μΓ _ _ ≫ Γ.map (coresolutionPairingFromPowers T τ τmap m F G d))
    (sectionsPairingFromPowers S I σ σmap n μI (J.obj F) (J.obj G))
    (fun d => by
      rw [ha d, hb d, hc d]
      exact h F G d) p q (p + q) rfl).symm

end CategoryTheory.Monad
