/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monad.BinaryPowerPairingProperty

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC uD vD u w
open CategoryTheory

namespace CategoryTheory.Monad

/-- Compatibility of given pairings `m k` and `n k` on the powers of `T` and `S` with the
functor `J`: for all `k`, `F` and `G`, `J` applied to `m k F G`, followed by `E k` and the map
induced by `β F G`, equals `β` followed by `E k` on both arguments and `n k`. -/
def binaryOriginalPowersProperty
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (T : Monad C) (S : Monad D) (J : C ⥤ D)
    (τ : C → C → C) (σ : D → D → D)
    (σmap : ∀ {A B A' B' : D}, (A ⟶ A') → (B ⟶ B') → (σ A B ⟶ σ A' B'))
    (m : ∀ k F G, τ ((monadPow T k).obj F) ((monadPow T k).obj G) ⟶ (monadPow T k).obj (τ F G))
    (n : ∀ k A B, σ ((monadPow S k).obj A) ((monadPow S k).obj B) ⟶ (monadPow S k).obj (σ A B))
    (β : ∀ F G, J.obj (τ F G) ≅ σ (J.obj F) (J.obj G))
    (E : ∀ k F, J.obj ((monadPow T k).obj F) ≅ (monadPow S k).obj (J.obj F)) : Prop :=
  ∀ k F G, J.map (m k F G) ≫ (E k (τ F G)).hom ≫ (monadPow S k).map (β F G).hom =
    (β ((monadPow T k).obj F) ((monadPow T k).obj G)).hom ≫
      σmap (E k F).hom (E k G).hom ≫ n k (J.obj F) (J.obj G)

end CategoryTheory.Monad
