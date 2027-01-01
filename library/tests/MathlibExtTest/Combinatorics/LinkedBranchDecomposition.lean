/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Internal.LinkedBranchDecomposition
import Mathlib.Data.Fintype.Powerset

namespace MathlibExtTest.Combinatorics.LinkedBranchDecomposition

open MetaMathlibExt BranchTree Relation

/-- The smaller of the sizes of a subset of a three-element set and its complement. -/
private def smaller (A : Finset (Fin 3)) : ℕ := min A.card (3 - A.card)

private theorem isConnectivity_smaller : IsConnectivity smaller :=
  ⟨by decide, by decide, by decide⟩

private def caterpillar : BranchTree (Fin 3) :=
  node (leaf {0}) (node (leaf {1}) (leaf {2}))

private theorem isBranchDecomposition_caterpillar : caterpillar.IsBranchDecomposition smaller 1 :=
  ⟨by decide, by decide, ⟨by decide, by decide⟩, by decide, by decide, ⟨by decide, by decide⟩,
    by decide, by decide⟩

-- The three-element set has a linked branch-decomposition of width one.
example : ∃ t : BranchTree (Fin 3), t.IsBranchDecomposition smaller 1 ∧ t.ground = Finset.univ ∧
    ∀ (m : ℕ) (e f : BranchTree (Fin 3)), ReflTransGen IsChild e t → m ≤ smaller e.ground →
      ReflTransGen (fun c d ↦ IsChild c d ∧ m ≤ smaller c.ground) f e →
        ∀ A, f.ground ⊆ A → A ⊆ e.ground → m ≤ smaller A := by
  obtain ⟨t, ht, hg, hlink⟩ := isBranchDecomposition_caterpillar.exists_linked isConnectivity_smaller
  exact ⟨t, ht, hg.trans (by decide), hlink⟩

-- The sets at the leaves must be disjoint and have at most one element.
example : ¬(node (leaf {0}) (leaf {0})).IsBranchDecomposition smaller 1 :=
  fun h ↦ absurd h.1 (by decide)

example : ¬(leaf {0, 1}).IsBranchDecomposition smaller 1 :=
  fun h ↦ absurd h.1 (by decide)

-- A connectivity function is zero at the empty set.
example : ¬IsConnectivity fun A : Finset (Fin 3) ↦ 3 - A.card :=
  fun h ↦ absurd h.empty (by decide)

end MathlibExtTest.Combinatorics.LinkedBranchDecomposition
