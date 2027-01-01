/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamatedProductSQUniversalSimpleKourovka4Problem45

/-! # The original SQ-universality statement and its infinite-index case -/

open MathlibExt.GroupTheory.AmalgamatedProductSQUniversalSimpleKourovka4Problem45Wanted

example : finiteAmalgamSQUniversal := finiteAmalgamSQUniversal_holds

example (G : Fin 2 → Type) [∀ i, Group (G i)] [∀ i, Countable (G i)]
    (C : Type) [Group C] [Finite C] (φ : ∀ i, C →* G i)
    (hφ : ∀ i, Function.Injective (φ i)) (hp : ∀ i, (φ i).range ≠ ⊤)
    (hi : (φ 0).range.index = 0) (J : Type) [Group J] [Countable J] :
    ∃ (Q : Type) (_ : Group Q) (q : Monoid.PushoutI φ →* Q), Function.Surjective q ∧
      ∃ f : J →* Q, Function.Injective f :=
  finiteAmalgamSQUniversal_holds G C φ hφ hp (by omega) J
