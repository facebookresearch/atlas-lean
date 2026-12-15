/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TarskiNumber
import Mathlib.Algebra.Group.PUnit

/-! # Tests of the Tarski-number conventions -/

open MathlibExt.GroupTheory

-- The definition does not allow one cover to count as a paradoxical decomposition.
example {G : Type*} [Group G] : IsEmpty (ParadoxicalDecomposition G 1) :=
  ⟨fun D ↦ (by decide : ¬ 2 ≤ (1 : ℕ)) D.two_le⟩

-- Even with unrestricted translating sets, two disjoint covers are impossible in the trivial
-- group: covering the identity on either side forces the same point into two different pieces.
example : tarskiNumber PUnit = ⊤ := by
  apply tarskiNumber_eq_top_iff.mpr
  refine ⟨fun D ↦ ?_⟩
  have hits (i : Fin 2) : ∃ g : D.translators i, (1 : PUnit) ∈ D.piece i g := by
    have h : (1 : PUnit) ∈ ⋃ g : D.translators i, (fun x : PUnit ↦ x * g.val) '' D.piece i g := by
      rw [D.covers i]
      exact Set.mem_univ _
    obtain ⟨g, x, hx, _⟩ := Set.mem_iUnion.mp h
    exact ⟨g, (Subsingleton.elim x 1) ▸ hx⟩
  obtain ⟨g, hg⟩ := hits 0
  obtain ⟨h, hh⟩ := hits 1
  have hij : (⟨0, g⟩ : Σ i : Fin 2, ↥(D.translators i)) ≠ ⟨1, h⟩ :=
    fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (congrArg Sigma.fst he)
  exact Set.disjoint_left.mp (D.disjoint (Set.mem_univ _) (Set.mem_univ _) hij) hg hh
