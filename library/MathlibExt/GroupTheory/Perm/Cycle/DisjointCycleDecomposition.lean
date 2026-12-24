/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Disjoint cycle decomposition of permutations
-/

namespace Equiv.Perm

/-- Every permutation `σ` of a finite type has a unique finite set of pairwise disjoint
cycles whose product, in any order, is `σ`. For the identity this set is empty.

Source: For permutations of $\{1, \ldots, n\}$,
[J. S. Milne, *Group Theory* (Chapter 4, Proposition 4.26, p. 66)][milne2025gt]
(not read; unverified). -/
public theorem existsUnique_disjoint_cycle_decomposition {α : Type*} [Finite α]
    (σ : Perm α) :
    ∃! s : Finset (Perm α), (∀ f ∈ s, f.IsCycle) ∧
      ∃ h : (s : Set (Perm α)).Pairwise Disjoint,
        s.noncommProd id (h.mono' fun _ _ ↦ Disjoint.commute) = σ := by
  classical
  let _ := Fintype.ofFinite α
  exact ⟨σ.cycleFactorsFinset, cycleFactorsFinset_eq_finset.mp rfl,
    fun _ hs ↦ (cycleFactorsFinset_eq_finset.mpr hs).symm⟩

end Equiv.Perm
