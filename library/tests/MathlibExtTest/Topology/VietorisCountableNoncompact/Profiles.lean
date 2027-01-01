/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.VietorisCountableNoncompact.Profiles

/-!
# Tests of containment profiles
-/

open VietorisSubgroups Set
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

attribute [local instance] vietorisTopology

/-- Containment tests cannot realize the entire power set, even if repetitions are allowed. -/
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace (Space G)] (B : ℕ → Space G) :
    ∃ s : Set ℕ, ∀ K : Space G, ¬ IsCompact (K.1 : Set G) → {i | K.1 ≤ (B i).1} ≠ s := by
  by_contra! h
  have hc : (univ : Set (Set ℕ)).Countable := (countable_profiles B).mono fun s _ ↦ h s
  have : Countable (Set ℕ) := countable_univ_iff.mp hc
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf
