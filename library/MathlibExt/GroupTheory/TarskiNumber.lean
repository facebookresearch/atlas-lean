/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Pairwise.Basic

/-! # Paradoxical decompositions and Tarski numbers -/

public section

open scoped BigOperators ENat

namespace MathlibExt.GroupTheory

/-- **$k$-paradoxical decomposition.** For `k ≥ 2`, choose a finite nonempty translating
set for each of the `k` covers of a group `G`. There is one piece for each translator in
that cover. All pieces, including pieces in different covers, are pairwise disjoint.
For each cover, the union of its right translates is all of `G`. The original pieces need
not cover `G`, and the translated pieces within a cover need not be disjoint.

Source: [M. Ershov, G. Golan and M. Sapir, *The Tarski numbers of groups*
(Definition 2.1, arXiv version p. 5)][ershov2015tarski]. -/
structure ParadoxicalDecomposition (G : Type*) [Group G] (k : ℕ) where
  /-- At least two covers are required. -/
  two_le : 2 ≤ k
  /-- The finite translating set in each cover. -/
  translators : Fin k → Finset G
  /-- Each translating set has at least one element. -/
  nonempty (i : Fin k) : (translators i).Nonempty
  /-- The piece corresponding to a member of the indicated translating set. -/
  piece (i : Fin k) (g : translators i) : Set G
  /-- Pieces are pairwise disjoint over all cover and translator indices. -/
  disjoint : (Set.univ : Set (Σ i : Fin k, ↥(translators i))).PairwiseDisjoint
    (fun a ↦ piece a.1 a.2)
  /-- Right translation of the pieces gives a cover of the group for each index. -/
  covers (i : Fin k) : (⋃ g : translators i, (fun x : G ↦ x * g.val) '' piece i g) = Set.univ

variable {G : Type*} [Group G] {k : ℕ}

/-- The total number of pieces is the sum of the translating-set sizes, not the cardinality
of their union. -/
def ParadoxicalDecomposition.pieceCount (D : ParadoxicalDecomposition G k) : ℕ :=
  ∑ i, (D.translators i).card

/-- **Tarski number of a group.** The infimum of the total piece counts of all
`2`-paradoxical decompositions. It takes values in the extended naturals and is infinity
when no such decomposition exists. The source defines the finite value for non-amenable
groups; the extended value is the empty-infimum convention.

Source: [M. Ershov, G. Golan and M. Sapir, *The Tarski numbers of groups*
(Definition 1.1 and the following paragraph, arXiv version p. 1)][ershov2015tarski]. -/
noncomputable def tarskiNumber (G : Type*) [Group G] : ℕ∞ :=
  ⨅ D : ParadoxicalDecomposition G 2, (D.pieceCount : ℕ∞)

/-- Each cover needs at least one translator, so a two-cover decomposition has at least two
pieces in total. In particular the extended-natural Tarski number is never zero. -/
theorem two_le_tarskiNumber (G : Type*) [Group G] : (2 : ℕ∞) ≤ tarskiNumber G := by
  apply le_iInf
  intro D
  change ((2 : ℕ) : ℕ∞) ≤ (D.pieceCount : ℕ∞)
  apply ENat.natCast_le_natCast.mpr
  rw [ParadoxicalDecomposition.pieceCount, Fin.sum_univ_two]
  exact Nat.add_le_add (Finset.card_pos.mpr (D.nonempty 0)) (Finset.card_pos.mpr (D.nonempty 1))

/-- Any two-cover decomposition supplies an upper bound for the Tarski number. -/
theorem tarskiNumber_le_pieceCount (D : ParadoxicalDecomposition G 2) :
    tarskiNumber G ≤ (D.pieceCount : ℕ∞) :=
  iInf_le _ D

/-- The Tarski number is infinite exactly when there is no two-cover decomposition. -/
theorem tarskiNumber_eq_top_iff :
    tarskiNumber G = ⊤ ↔ IsEmpty (ParadoxicalDecomposition G 2) :=
  ENat.iInf_natCast_eq_top

end MathlibExt.GroupTheory
