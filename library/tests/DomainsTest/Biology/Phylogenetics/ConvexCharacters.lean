/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ConvexCharacters
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Tests for convex characters with large states

* The character with a single state and the character whose states are the singletons are
  convex on every tree; the minimal subtree spanning one taxon is the leaf of that taxon.
* For $k \le n$ the single-state character is counted, so $g_k(T) \ge 1$, and $g_1(T) \ge 2$ on
  at least two taxa; for $n < k$ no state can have $k$ taxa, so $g_k(T) = 0$; and $g_k(T)$ does
  not increase with $k$.
* Every tree is fully $2$-loaded, through the singletons, which are the sides of the edges at the
  leaves; every tree on at most $k - 1$ taxa is fully $k$-loaded, through the block of all taxa.
* Every tree on at most three taxa is a caterpillar.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.ConvexCharacters

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open Domains.Biology.Phylogenetics.ConvexCharacters

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The character with a single state is convex: it has no two distinct states. -/
theorem isConvexCharacter_indiscrete [Nonempty X] (T : UnrootedBinaryTree X) :
    IsConvexCharacter T (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) := by
  intro A hA B hB hAB
  rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hA hB
  exact (hAB (hA.trans hB.symm)).elim

omit [Fintype X] [DecidableEq X] in
/-- Every vertex of the minimal subtree spanning one taxon is the leaf of that taxon: a path from
a vertex to itself has no edge. -/
theorem eq_label_of_mem_spanVerts_singleton {T : UnrootedBinaryTree X} {x : X} {v : T.V}
    (hv : v ∈ spanVerts T {x}) : v = T.label x := by
  obtain ⟨y, hy, z, hz, p, hp, hvp⟩ := hv
  rw [Finset.mem_singleton] at hy hz
  subst hy hz
  cases p with
  | nil => simpa using hvp
  | cons h q => exact absurd q.end_mem_support ((SimpleGraph.Walk.cons_isPath_iff h q).mp hp).2

/-- The character whose states are the singletons is convex: distinct taxa have distinct
leaves. -/
theorem isConvexCharacter_bot (T : UnrootedBinaryTree X) : IsConvexCharacter T ⊥ := by
  intro A hA B hB hAB
  obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.1 hA
  obtain ⟨y, -, rfl⟩ := Finpartition.mem_bot_iff.1 hB
  refine Set.disjoint_left.2 fun v hx hy => hAB ?_
  have h := (eq_label_of_mem_spanVerts_singleton hx).symm.trans
    (eq_label_of_mem_spanVerts_singleton hy)
  rw [T.label.injective (Subtype.ext h)]

/-- For $k \le n$ the single-state character has all its states of size at least $k$, so
$g_k(T) \ge 1$. -/
theorem one_le_convexCharacterCount [Nonempty X] (T : UnrootedBinaryTree X) {k : ℕ}
    (hk : k ≤ Fintype.card X) : 1 ≤ convexCharacterCount k T := by
  have : Nonempty {F : Finpartition (Finset.univ : Finset X) //
      IsConvexCharacter T F ∧ ∀ A ∈ F.parts, k ≤ A.card} := by
    refine ⟨⟨Finpartition.indiscrete Finset.univ_nonempty.ne_empty,
      isConvexCharacter_indiscrete T, fun A hA => ?_⟩⟩
    rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hA
    rwa [hA, Finset.card_univ]
  exact Nat.card_pos

/-- On at least two taxa, the single-state character and the character whose states are the
singletons are two distinct convex characters, so $g_1(T) \ge 2$. -/
theorem one_lt_convexCharacterCount_one (T : UnrootedBinaryTree X) (hn : 2 ≤ Fintype.card X) :
    1 < convexCharacterCount 1 T := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have hpos (F : Finpartition (Finset.univ : Finset X)) : ∀ A ∈ F.parts, 1 ≤ A.card :=
    fun A hA => Finset.card_pos.2 (F.nonempty_of_mem_parts hA)
  have hne : Finpartition.indiscrete Finset.univ_nonempty.ne_empty ≠
      (⊥ : Finpartition (Finset.univ : Finset X)) := by
    intro h
    have h' := congrArg (fun P : Finpartition (Finset.univ : Finset X) => P.parts.card) h
    simp only [Finpartition.indiscrete_parts, Finset.card_singleton, Finpartition.card_bot,
      Finset.card_univ] at h'
    omega
  rw [convexCharacterCount, Finite.one_lt_card_iff_nontrivial]
  exact nontrivial_of_ne ⟨_, isConvexCharacter_indiscrete T, hpos _⟩
    ⟨⊥, isConvexCharacter_bot T, hpos ⊥⟩ fun h => hne (Subtype.mk.inj h)

/-- For $n < k$ every character has a state with fewer than $k$ taxa, so $g_k(T) = 0$. -/
theorem convexCharacterCount_eq_zero [Nonempty X] (T : UnrootedBinaryTree X) {k : ℕ}
    (hk : Fintype.card X < k) : convexCharacterCount k T = 0 := by
  rw [convexCharacterCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun F => ?_⟩
  obtain ⟨A, hA⟩ := F.1.parts_nonempty Finset.univ_nonempty.ne_empty
  have h₁ := F.2.2 A hA
  have h₂ : A.card ≤ Fintype.card X := Finset.card_le_univ A
  omega

/-- Asking for one more taxon per state can only lose characters: $g_{k+1}(T) \le g_k(T)$. -/
theorem convexCharacterCount_succ_le (T : UnrootedBinaryTree X) (k : ℕ) :
    convexCharacterCount (k + 1) T ≤ convexCharacterCount k T :=
  Nat.card_le_card_of_injective
    (fun F => ⟨F.1, F.2.1, fun A hA => Nat.le_of_succ_le (F.2.2 A hA)⟩)
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)

/-- Every singleton is the set of taxa on one side of an edge: the complement of the set of all
other taxa, a cluster seen from the leaf of the taxon. -/
theorem singleton_mem_edgeSplits (T : UnrootedBinaryTree X) (x : X) : {x} ∈ edgeSplits T := by
  have h := compl_mem_edgeSplits (mem_edgeSplits_of_mem_clusterSet
    (insert_image_singleton_subset_clusterSet T x (Finset.mem_insert_self _ _)))
  rwa [Finset.compl_erase, Finset.compl_univ, insert_empty_eq] at h

/-- Every tree is fully $2$-loaded, through the partition into singletons. -/
theorem isFullyLoaded_two (T : UnrootedBinaryTree X) : IsFullyLoaded 2 T := by
  have hcard : ∀ A ∈ (⊥ : Finpartition (Finset.univ : Finset X)).parts, A.card = 1 := by
    intro A hA
    obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.1 hA
    exact Finset.card_singleton x
  refine ⟨⊥, fun A hA => ?_, fun A hA => Or.inl (hcard A hA), ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.1 hA
    exact Or.inr (singleton_mem_edgeSplits T x)
  · rw [Finset.filter_false_of_mem fun A hA => not_not_intro (hcard A hA), Finset.card_empty]
    exact zero_le_one

/-- Every tree on at most $k - 1$ taxa is fully $k$-loaded, through the single block of all
taxa. -/
theorem isFullyLoaded_of_card_le [Nonempty X] (T : UnrootedBinaryTree X) {k : ℕ}
    (hk : Fintype.card X ≤ k - 1) : IsFullyLoaded k T := by
  refine ⟨Finpartition.indiscrete Finset.univ_nonempty.ne_empty, fun A hA => ?_,
    fun A hA => ?_, ?_⟩
  · rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hA
    exact Or.inl hA
  · rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hA
    rw [hA, Finset.card_univ]
    rcases hk.lt_or_eq with h | h
    · exact Or.inr (Nat.mod_eq_of_lt h).symm
    · exact Or.inl h
  · rw [Finpartition.indiscrete_parts]
    exact (Finset.card_filter_le _ _).trans (Finset.card_singleton _).le

omit [DecidableEq X] in
/-- Every tree on at most three taxa is a caterpillar. -/
theorem isCaterpillar_of_card_le_three (T : UnrootedBinaryTree X) (h : Fintype.card X ≤ 3) :
    IsCaterpillar T :=
  Or.inl h

end DomainsTest.Biology.Phylogenetics.ConvexCharacters
