/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Span

open MathlibExt.GroupTheory.LinearGroupFreePair

variable {G K : Type} [Group G] [Field K] {n : ℕ} (ρ : G →* Mat n K)

example : ∃ H : Subgroup G, H.FiniteIndex ∧ Paired (ρ.comp H.subtype) :=
  exists_paired ρ

example [IsAlgClosed K] (hp : Paired ρ) (hi : ∀ W : Submodule K (Fin n → K),
    (∀ g, ∀ v ∈ W, (ρ g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) : Separates ρ :=
  hp.separates (span_top hi) (RingHom.id K)
