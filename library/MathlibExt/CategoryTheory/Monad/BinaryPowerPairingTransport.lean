/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monad.BinaryPowerPairing

/-!
# Iterating compatible monad pairings

Let `T` and `S` be monads, `J` a functor between their categories and `e : T ⋙ J ≅ J ⋙ S`. If
pairings for `T` and `S` are compatible with `J`, then so are the iterated pairings on all powers.
The theorem also assumes that `σmap` is functorial, that the comparisons `E k` of the powers are
natural and given recursively by `e`, and that the iterated pairings of `S` are natural.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC uD vD
open CategoryTheory

namespace CategoryTheory.Monad

set_option backward.isDefEq.respectTransparency.types false in
/-- Suppose that the pairings `m` and `n` are compatible with `J` (`hbase`), that `σmap`
preserves identities and composition (`hσid`, `hσcomp`), that `E 0` is the identity and
`E (k + 1)` is `E k` followed by the map induced by `e` (`hEzero`, `hEsucc`), that every `E k`
is natural (`hEnat`), and that the iterated pairings of `S` are natural (`hNnat`). Then the
iterated pairings of `m` and `n` are compatible with `J` on every power `k`. -/
theorem binaryPowerPairing_intertwining
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (T : Monad C) (S : Monad D) (J : C ⥤ D)
    (τ : C → C → C) (σ : D → D → D)
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (hσid : ∀ A B, σmap (𝟙 A) (𝟙 B) = 𝟙 (σ A B))
    (hσcomp : ∀ {A B A' B' A'' B'' : D}
      (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B''),
      σmap f g ≫ σmap f' g' = σmap (f ≫ f') (g ≫ g'))
    (m : ∀ A B, τ (T.obj A) (T.obj B) ⟶ T.obj (τ A B))
    (n : ∀ A B, σ (S.obj A) (S.obj B) ⟶ S.obj (σ A B))
    (e : T.toFunctor ⋙ J ≅ J ⋙ S.toFunctor)
    (β : ∀ F G, J.obj (τ F G) ≅ σ (J.obj F) (J.obj G))
    (E : ∀ k F, J.obj ((monadPow T k).obj F) ≅ (monadPow S k).obj (J.obj F))
    (hEzero : ∀ F, (E 0 F).hom = 𝟙 (J.obj F))
    (hEsucc : ∀ k F, (E (k + 1) F).hom =
      (E k (T.obj F)).hom ≫ (monadPow S k).map (e.hom.app F))
    (hEnat : ∀ k {F G : C} (f : F ⟶ G),
      J.map ((monadPow T k).map f) ≫ (E k G).hom =
        (E k F).hom ≫ (monadPow S k).map (J.map f))
    (hNnat : ∀ k {A B A' B' : D} (f : A ⟶ A') (g : B ⟶ B'),
      σmap ((monadPow S k).map f) ((monadPow S k).map g) ≫ binaryPowerPairing S σ n k A' B' =
        binaryPowerPairing S σ n k A B ≫ (monadPow S k).map (σmap f g))
    (hbase : ∀ F G, J.map (m F G) ≫ e.hom.app (τ F G) ≫ S.map (β F G).hom =
      (β (T.obj F) (T.obj G)).hom ≫ σmap (e.hom.app F) (e.hom.app G) ≫ n (J.obj F) (J.obj G))
    (k : ℕ) (F G : C) :
    J.map (binaryPowerPairing T τ m k F G) ≫ (E k (τ F G)).hom ≫
        (monadPow S k).map (β F G).hom =
      (β ((monadPow T k).obj F) ((monadPow T k).obj G)).hom ≫
        σmap (E k F).hom (E k G).hom ≫ binaryPowerPairing S σ n k (J.obj F) (J.obj G) := by
  induction k generalizing F G with
  | zero =>
      change J.map (𝟙 (τ F G)) ≫ (E 0 (τ F G)).hom ≫ (β F G).hom =
        (β F G).hom ≫ σmap (E 0 F).hom (E 0 G).hom ≫ 𝟙 _
      rw [J.map_id, hEzero, hEzero, hEzero, hσid]
      simp only [Category.id_comp, Category.comp_id]
  | succ k ih =>
      let P := monadPow S k
      let a := (β ((monadPow T k).obj (T.obj F)) ((monadPow T k).obj (T.obj G))).hom
      let b := σmap (E k (T.obj F)).hom (E k (T.obj G)).hom
      let c := binaryPowerPairing S σ n k (J.obj (T.obj F)) (J.obj (T.obj G))
      let d := σmap (P.map (e.hom.app F)) (P.map (e.hom.app G))
      let q := binaryPowerPairing S σ n k (S.obj (J.obj F)) (S.obj (J.obj G))
      have hnat : c ≫ P.map (σmap (e.hom.app F) (e.hom.app G)) = d ≫ q :=
        (hNnat k (e.hom.app F) (e.hom.app G)).symm
      have hcomp : b ≫ d = σmap (E (k + 1) F).hom (E (k + 1) G).hom := by
        change σmap (E k (T.obj F)).hom (E k (T.obj G)).hom ≫
            σmap (P.map (e.hom.app F)) (P.map (e.hom.app G)) = _
        rw [hσcomp, hEsucc k F, hEsucc k G]
      change J.map (binaryPowerPairing T τ m k (T.obj F) (T.obj G) ≫
          (monadPow T k).map (m F G)) ≫ (E (k + 1) (τ F G)).hom ≫
          P.map (S.map (β F G).hom) =
        a ≫ σmap (E (k + 1) F).hom (E (k + 1) G).hom ≫ (q ≫ P.map (n (J.obj F) (J.obj G)))
      calc
        _ = J.map (binaryPowerPairing T τ m k (T.obj F) (T.obj G)) ≫
            J.map ((monadPow T k).map (m F G)) ≫
            (E k (T.obj (τ F G))).hom ≫ P.map (e.hom.app (τ F G)) ≫
            P.map (S.map (β F G).hom) := by
              rw [J.map_comp, hEsucc k (τ F G)]
              simp only [P, Category.assoc]
        _ = J.map (binaryPowerPairing T τ m k (T.obj F) (T.obj G)) ≫
            (E k (τ (T.obj F) (T.obj G))).hom ≫
            P.map (J.map (m F G) ≫ e.hom.app (τ F G) ≫ S.map (β F G).hom) := by
              rw [← Category.assoc (J.map ((monadPow T k).map (m F G))), hEnat k (m F G)]
              simp only [Functor.map_comp, P, Category.assoc]
        _ = J.map (binaryPowerPairing T τ m k (T.obj F) (T.obj G)) ≫
            (E k (τ (T.obj F) (T.obj G))).hom ≫ P.map (β (T.obj F) (T.obj G)).hom ≫
            P.map (σmap (e.hom.app F) (e.hom.app G)) ≫ P.map (n (J.obj F) (J.obj G)) := by
              rw [hbase F G, Functor.map_comp, Functor.map_comp]
        _ = a ≫ b ≫ c ≫ P.map (σmap (e.hom.app F) (e.hom.app G)) ≫
            P.map (n (J.obj F) (J.obj G)) := by
              have hi := ih (T.obj F) (T.obj G)
              simpa only [a, b, c, P, Category.assoc] using
                congrArg (fun t => t ≫ P.map (σmap (e.hom.app F) (e.hom.app G)) ≫
                  P.map (n (J.obj F) (J.obj G))) hi
        _ = a ≫ b ≫ d ≫ q ≫ P.map (n (J.obj F) (J.obj G)) := by
              rw [← Category.assoc c, hnat]
              simp only [Category.assoc]
        _ = a ≫ σmap (E (k + 1) F).hom (E (k + 1) G).hom ≫
            (q ≫ P.map (n (J.obj F) (J.obj G))) := by
              rw [← Category.assoc b, hcomp]

end CategoryTheory.Monad
