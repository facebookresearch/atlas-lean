/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Enlargement

/-! # Embedding an extra group when the amalgam has infinite index on one side -/

open Monoid MathlibExt.GroupTheory.AmalgamSQ

variable {G : Fin 2 → Type} [∀ i, Group (G i)] {C D : Type} [Group C] [Finite C] [Group D]
    {φ : ∀ i, C →* G i}

example (hφ : ∀ i, Function.Injective (φ i)) (hp : ∀ i, (φ i).range ≠ ⊤)
    (hi : (φ 0).range.index = 0) (d : Bool → D) (hne : ∀ i, d i ≠ 1)
    (gen : ∀ K : Subgroup D, (∀ i, d i ∈ K) → K = ⊤) :
    ∃ (Q : Type) (_ : Group Q) (q : PushoutI φ →* Q), Function.Surjective q ∧
      ∃ f : D →* Q, Function.Injective f :=
  (Enlargement.action D hφ hp (by omega)).quotient d hne gen
