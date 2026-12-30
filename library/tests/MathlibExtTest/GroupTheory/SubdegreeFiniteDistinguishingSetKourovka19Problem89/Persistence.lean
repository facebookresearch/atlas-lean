/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Persistence

namespace DistinguishingSet

-- A forbidden region may contain the point to be fixed, or even the entire space.
example (h : ∀ C : (G : Type) → [Group G] → Prop, HasWitnesses C →
    ∀ (F : Type) [Group F] [Finite F], C F → Subsingleton F) :
    ∃ B : Set Bool, B = ∅ ∧ ∀ g ∈ (⊥ : Subgroup (Equiv.Perm Bool)),
      g '' B = B → g true = true := by
  let J : Subgroup (Equiv.Perm Bool) := ⊥
  obtain ⟨S, B, _, hd, hb, _, hfix⟩ := force_point (J := J) h
    (fun _ => Set.toFinite _) (fun _ _ _ _ => ⟨∅, Set.finite_empty, Set.empty_disjoint _,
      fun g hg _ _ _ => by rw [show g = 1 from hg]; rfl⟩) true Set.univ (Set.toFinite _)
  exact ⟨B, Set.eq_empty_of_forall_notMem fun _ hx =>
    Set.disjoint_left.mp hd (hb hx) (Set.mem_univ _), hfix⟩

end DistinguishingSet
