/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monad.BinaryPowerPairingTransport

/-! # Compatibility of monad pairings with a functor -/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC uD vD
open CategoryTheory

namespace CategoryTheory.Monad

/-- Compatibility of a pairing `m` for `T` and a pairing `n` for `S` with the functor `J`: for
all `F` and `G`, `J` applied to `m F G`, followed by `e` and the map induced by `β F G`, equals
`β` followed by `e` on both arguments and `n`. -/
def binaryPairingBaseProperty
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (T : Monad C) (S : Monad D) (J : C ⥤ D)
    (τ : C → C → C) (σ : D → D → D)
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (m : ∀ F G, τ (T.obj F) (T.obj G) ⟶ T.obj (τ F G))
    (n : ∀ A B, σ (S.obj A) (S.obj B) ⟶ S.obj (σ A B))
    (e : T.toFunctor ⋙ J ≅ J ⋙ S.toFunctor)
    (β : ∀ F G, J.obj (τ F G) ≅ σ (J.obj F) (J.obj G)) : Prop :=
  ∀ F G, J.map (m F G) ≫ e.hom.app (τ F G) ≫ S.map (β F G).hom =
    (β (T.obj F) (T.obj G)).hom ≫ σmap (e.hom.app F) (e.hom.app G) ≫ n (J.obj F) (J.obj G)

/-- Compatibility of the iterated pairings of `m` and `n` with the functor `J`: for all `k`, `F`
and `G`, `J` applied to the pairing on the `k`-th power of `T`, followed by `E k` and the map
induced by `β F G`, equals `β` followed by `E k` on both arguments and the pairing on the `k`-th
power of `S`. -/
def binaryPairingPowersProperty
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (T : Monad C) (S : Monad D) (J : C ⥤ D)
    (τ : C → C → C) (σ : D → D → D)
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (m : ∀ F G, τ (T.obj F) (T.obj G) ⟶ T.obj (τ F G))
    (n : ∀ A B, σ (S.obj A) (S.obj B) ⟶ S.obj (σ A B))
    (β : ∀ F G, J.obj (τ F G) ≅ σ (J.obj F) (J.obj G))
    (E : ∀ k F, J.obj ((monadPow T k).obj F) ≅ (monadPow S k).obj (J.obj F)) : Prop :=
  ∀ k F G, J.map (binaryPowerPairing T τ m k F G) ≫ (E k (τ F G)).hom ≫
      (monadPow S k).map (β F G).hom =
    (β ((monadPow T k).obj F) ((monadPow T k).obj G)).hom ≫
      σmap (E k F).hom (E k G).hom ≫ binaryPowerPairing S σ n k (J.obj F) (J.obj G)

end CategoryTheory.Monad
