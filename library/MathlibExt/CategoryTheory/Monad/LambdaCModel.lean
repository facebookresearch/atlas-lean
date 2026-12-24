/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monad.Kleisli
public import MathlibExt.CategoryTheory.Monad.StrongMonad

/-!
# λc-models

A λc-model is a category with finite products, a strong monad satisfying the mono requirement,
and, for all objects $A$ and $B$, a $T$-exponential $(TB)^A$: an object whose morphisms from an
object $C$ correspond, naturally in $C$, to the Kleisli morphisms from $C \times A$ to $B$.

## Main definitions

* `CategoryTheory.LambdaCModel`: a λc-model on a category with finite products.

## Implementation notes

The natural isomorphism of a $T$-exponential is given by a bijection for each object together with
its naturality. The Kleisli category is Mathlib's `CategoryTheory.Kleisli`; the definition does not
use `CategoryTheory.kleisliCategory_spec`.
-/

public section

namespace CategoryTheory

universe v u

open Limits

/-- **λc-models.** A *λc-model* is a category $\mathcal{C}$ with finite products, a strong monad
$(T, \eta, \mu, t)$ satisfying the mono requirement, and a *$T$-exponential* $(TB)^A$ for all
objects $A$, $B$: an object with an isomorphism
$\mathcal{C}_T(C \times A, B) \cong \mathcal{C}(C, (TB)^A)$ natural in $C$, where
$\mathcal{C}_T$ is the Kleisli category.

Here $\mathcal{C}$ has a terminal object and binary products. The strong monad is a monad
(`monad`) with a family of morphisms (`strength`) satisfying `CategoryTheory.IsStrongMonad`
(`isStrongMonad`), and the mono requirement (`mono_unit`) says that every unit
$\eta_A : A \to TA$ is a monomorphism. For all objects $A$ and $B$, `exp` gives the object
$(TB)^A$, `expEquiv` gives, for each object $C$, the bijection between the morphisms from
$C \times A$ to $B$ in the Kleisli category and the morphisms from $C$ to $(TB)^A$, and
`expEquiv_naturality` is its naturality in $C$: for $g : C' \to C$, precomposing a Kleisli
morphism with the image of $g \times \mathrm{id}_A$ under the functor from $\mathcal{C}$ to
$\mathcal{C}_T$ corresponds to precomposing its image with $g$.

Source: [E. Moggi, *Notions of computation and monads* (Section 3.1, Definition 3.9)
(not read; unverified)][moggi1991notions]. -/
structure LambdaCModel (C : Type u) [Category.{v} C] [HasTerminal C] [HasBinaryProducts C] where
  monad : Monad C
  strength : ∀ A B : C, A ⨯ monad.obj B ⟶ monad.obj (A ⨯ B)
  isStrongMonad : (IsStrongMonad C).1 monad strength
  mono_unit (A : C) : Mono (monad.η.app A)
  exp (A B : C) : C
  expEquiv (A B X : C) :
    ((Kleisli.Adjunction.toKleisli monad).obj (X ⨯ A) ⟶
        (Kleisli.Adjunction.toKleisli monad).obj B) ≃ (X ⟶ exp A B)
  expEquiv_naturality (A B : C) {X Y : C} (g : Y ⟶ X)
    (f : (Kleisli.Adjunction.toKleisli monad).obj (X ⨯ A) ⟶
      (Kleisli.Adjunction.toKleisli monad).obj B) :
    expEquiv A B Y ((Kleisli.Adjunction.toKleisli monad).map (prod.map g (𝟙 A)) ≫ f) =
      g ≫ expEquiv A B X f

-- The docstring of `LambdaCModel` describes these fields.
attribute [nolint docBlame] LambdaCModel.monad LambdaCModel.strength LambdaCModel.isStrongMonad
  LambdaCModel.mono_unit LambdaCModel.exp LambdaCModel.expEquiv LambdaCModel.expEquiv_naturality

end CategoryTheory
