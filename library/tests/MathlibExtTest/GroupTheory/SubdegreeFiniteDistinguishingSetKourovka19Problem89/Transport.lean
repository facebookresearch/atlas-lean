/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Transport

namespace DistinguishingSet

-- In a free action on the naturals the suborbits are singletons and every
-- nonidentity element moves the entire space.
example (h : ∀ C : (K : Type) → [Group K] → Prop, HasWitnesses C →
    ∀ (F : Type) [Group F] [Finite F], C F → Subsingleton F)
    (G : Subgroup (Equiv.Perm ℕ))
    (hc : @IsClosed _ Equiv.Perm.pointwiseTopology (G : Set (Equiv.Perm ℕ)))
    (free : ∀ g ∈ G, ∀ x : ℕ, g x = x → g = 1) :
    ∃ X : Set ℕ, ∀ g ∈ G, g '' X = X → g = 1 := by
  apply compact_reduction h ℕ G hc
  · intro a b
    refine (Set.finite_singleton b).subset ?_
    rintro _ ⟨g, hg, ha, rfl⟩
    rw [free g hg a ha]
    rfl
  · intro g hg hn
    exact Set.infinite_univ.mono fun x _ he => hn (free g hg x he)

end DistinguishingSet
