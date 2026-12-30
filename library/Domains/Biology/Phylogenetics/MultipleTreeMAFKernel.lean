/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Tree.LeafChain
public import MathlibExt.Combinatorics.Tree.SplitAgreement
public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
public import CSLibExt.Complexity.NPComplete.TBRDistanceDefs
public import Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness
import Mathlib.Tactic.FinCases

/-! # Common pendant subtrees and a backtracking quartet

We use the oriented edge splits of actual leaf-labelled unrooted binary trees. The topology on
one block is determined by the traces of these splits, with empty and full traces ignored.
Two nonempty blocks span disjoint subtrees exactly when some edge separates them: take an edge
on the connecting path in one direction, and the components of the cut edge in the other.
The split formulation thus works on the original taxa throughout, including after restriction.

The quartet below distinguishes the consecutive-parent test of §2 from a simple-path test. It
refutes the reduced-to-full implication of Lemma 2 for the consecutive-parent test, not a chain
rule that requires a simple path. The subtree result uses the common *attachment*, not just
the unrooted topology on the pruned taxa.
-/

@[expose] public section

namespace Phylogenetics.MultipleTreeMAF

open Finset SplitAgreement
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

variable {X I : Type} [Fintype X] [DecidableEq X]

/-- Both oriented sides of every edge of a finite unrooted binary tree, together with the empty
and full sides. The two constant sides stay present after restricting to any subset of the taxa.

Sources: split representation of tree restriction, Semple and Steel, *Phylogenetics* (2003),
§3.1; constant-side convention introduced here. -/
noncomputable def sides (T : UnrootedBinaryTree X) : Finset (Finset X) :=
  insert ∅ (insert univ (edgeSplits T))

private theorem side_mem {T : UnrootedBinaryTree X} {A : Finset X} (h : A ∈ edgeSplits T) :
    A ∈ sides T := mem_insert_of_mem (mem_insert_of_mem h)

private theorem singleton_side (T : UnrootedBinaryTree X) (a : X) : {a} ∈ edgeSplits T := by
  have h := compl_mem_edgeSplits
    (mem_edgeSplits_of_mem_clusterSet (isBinaryHierarchy_clusterSet T a).1)
  simpa using h

private theorem split_inside_of_varies {T : UnrootedBinaryTree X} {S A : Finset X}
    (hA : A ∈ edgeSplits T) (hS : S ∈ edgeSplits T) {s : X} (hs : s ∈ S)
    (h : ¬ ∀ x ∈ S, (x ∈ A ↔ s ∈ A)) : A ⊆ S ∨ Aᶜ ⊆ S := by
  rcases compatible_of_mem_edgeSplits hA hS with hd | hd | hd | hd
  · exact (h fun x hx => iff_of_false (fun ha => disjoint_left.mp hd ha hx)
        (fun ha => disjoint_left.mp hd ha hs)).elim
  · exact Or.inl (disjoint_compl_right_iff.mp hd)
  · have hsub : S ⊆ A := disjoint_compl_left_iff.mp hd
    exact (h fun x hx => iff_of_true (hsub hx) (hsub hs)).elim
  · exact Or.inr (disjoint_compl_right_iff.mp hd)

private def rep (S : Finset X) (s x : X) : X := if x ∈ S then s else x

private theorem pull_inside (S A : Finset X) (s : X) (h : A ⊆ S) :
    univ.filter (fun x => rep S s x ∈ A) = if s ∈ A then S else ∅ := by
  ext x
  simp only [mem_filter, mem_univ, true_and]
  by_cases hx : x ∈ S
  · by_cases hs : s ∈ A <;> simp [rep, hx, hs]
  · have hn : x ∉ A := fun hA => hx (h hA)
    by_cases hs : s ∈ A <;> simp [rep, hx, hs, hn]

private theorem pull_compl_inside (S A : Finset X) (s : X) (h : Aᶜ ⊆ S) :
    univ.filter (fun x => rep S s x ∈ A) = if s ∈ A then univ else Sᶜ := by
  ext x
  simp only [mem_filter, mem_univ, true_and]
  by_cases hx : x ∈ S
  · by_cases hs : s ∈ A <;> simp [rep, hx, hs]
  · have hxA : x ∈ A := by
      by_contra hn
      exact hx (h (mem_compl.mpr hn))
    by_cases hs : s ∈ A <;> simp [rep, hx, hs, hxA]

/-- **Common pendant subtree reduction.** In a family of finite unrooted binary trees, assume
`S` is an oriented edge side of every tree and the edge sides contained in `S` agree in every
tree. These are the descendant clusters of the pendant subtree rooted at its attachment.
For any representative `s ∈ S` and bound `k`, restricting to the outside taxa and `s` preserves
existence of an agreement forest of at most `k` blocks, in both directions.

Sources: Kelk, Meuwese and van Iersel, JGAA 30 (2026), §3, Lemma 1 and footnote 3,
doi:10.7155/jgaa.v30i1.3194. The proof in terms of oriented edge sides is derived here. -/
theorem commonPendant_reduction (T : I → UnrootedBinaryTree X) (S : Finset X) (s : X)
    (hs : s ∈ S) (hedge : ∀ i, S ∈ edgeSplits (T i))
    (hshared : ∀ i j, ∀ A : Finset X, A ⊆ S → A ∈ edgeSplits (T i) → A ∈ edgeSplits (T j))
    (k : ℕ) : FeasibleOn (fun i => sides (T i)) (insert s Sᶜ) k ↔
      FeasibleOn (fun i => sides (T i)) univ k := by
  apply feasibleOn_retract_iff _ _ (rep S s)
  · intro x
    by_cases hx : x ∈ S <;> simp [rep, hx]
  · intro i A hA
    simp only [sides, mem_insert] at hA
    rcases hA with rfl | rfl | hA
    · simp [sides]
    · simp [sides]
    by_cases hc : ∀ x ∈ S, (x ∈ A ↔ s ∈ A)
    · have he : univ.filter (fun x => rep S s x ∈ A) = A := by
        ext x
        simp only [mem_filter, mem_univ, true_and]
        by_cases hx : x ∈ S
        · simpa [rep, hx] using (hc x hx).symm
        · simp [rep, hx]
      rw [he]
      exact side_mem hA
    · rcases split_inside_of_varies hA (hedge i) hs hc with h | h
      · rw [pull_inside S A s h]
        split
        · exact side_mem (hedge i)
        · simp [sides]
      · rw [pull_compl_inside S A s h]
        split
        · simp [sides]
        · exact side_mem (compl_mem_edgeSplits (hedge i))
  · rintro i A hA ⟨x, hx⟩ j
    simp only [sides, mem_insert] at hA
    rcases hA with rfl | rfl | hA
    · simp [sides]
    · simp [sides]
    have hxS : x ∈ S := by
      by_contra hn
      exact hx (by simp [rep, hn])
    have hvar : ¬ ∀ y ∈ S, (y ∈ A ↔ s ∈ A) := fun hc => hx (by simpa [rep, hxS] using hc x hxS)
    rcases split_inside_of_varies hA (hedge i) hs hvar with h | h
    · exact side_mem (hshared i j A h hA)
    · simpa using side_mem (compl_mem_edgeSplits (hshared i j Aᶜ h (compl_mem_edgeSplits hA)))

/-- For distinct taxa `a,b` forming a common cherry (the pair is an edge side in every unrooted
binary tree of the family), deleting `b` preserves feasibility for every block bound `k`.
No separate agreement assumption about the inside of a two-leaf subtree is needed.

Sources: Kelk, Meuwese and van Iersel, JGAA 30 (2026), §3, Figure 5 and Lemma 1; derived here. -/
theorem commonCherry_reduction (T : I → UnrootedBinaryTree X) (a b : X) (hab : a ≠ b)
    (hcherry : ∀ i, {a, b} ∈ edgeSplits (T i)) (k : ℕ) :
    FeasibleOn (fun i => sides (T i)) (univ.erase b) k ↔
      FeasibleOn (fun i => sides (T i)) univ k := by
  have he : insert a ({a, b}ᶜ : Finset X) = univ.erase b := by
    ext x
    by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all
  rw [← he]
  apply commonPendant_reduction T {a, b} a (by simp) hcherry
  intro i j A hsub hA
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · have h : A = {a, b} := subset_antisymm hsub (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · exact mem_singleton.mp hx ▸ hb)
    exact h ▸ hcherry j
  · have h : A = {a} := by
      ext x
      have hx := @hsub x
      simp only [mem_insert, mem_singleton] at hx ⊢
      grind
    exact h ▸ singleton_side (T j) a
  · have h : A = {b} := by
      ext x
      have hx := @hsub x
      simp only [mem_insert, mem_singleton] at hx ⊢
      grind
    exact h ▸ singleton_side (T j) b
  · have h : A = ∅ := by
      ext x
      have hx := @hsub x
      simp only [mem_insert, mem_singleton] at hx ⊢
      grind
    exact False.elim (by
      have hcl := splitSet_eq_edgeSplits (T i) a
      rw [h, ← hcl] at hA
      rcases mem_union.mp hA with h₁ | h₁
      · exact (isBinaryHierarchy_clusterSet (T i) a).2.1 _ h₁ |>.1.ne_empty rfl
      · obtain ⟨C, hC, hzero⟩ := mem_image.mp h₁
        have hn := notMem_of_mem_clusterSet (T i) a hC
        have hm := mem_compl.mpr hn
        rw [hzero] at hm
        exact notMem_empty a hm)

open MetaMathlibExt.Complexity.NPComplete.TBRDistance

/-- Edge and leaf lists for the quartet with central vertices `0,1` and leaves `2,3,4,5`.
The Boolean selects the labelling `01|23` or `02|13`.

Sources: four-taxon example derived here for Kelk, Meuwese and van Iersel, JGAA 30 (2026), §2. -/
abbrev quartetData (crossed : Bool) : TreeData :=
  (6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)], if crossed then [2, 4, 3, 5] else [2, 3, 4, 5])

private theorem connected_quartet : (graph (quartetData false)).Connected := by
  have hr : ∀ v : Fin 6, (graph (quartetData false)).Reachable 0 v := by
    intro v
    fin_cases v
    · rfl
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    all_goals
      have h01 : (graph (quartetData false)).Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
      exact h01.trans (SimpleGraph.Adj.reachable (by decide))
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

/-- Both labellings of the five-edge quartet describe finite unrooted binary phylogenetic trees
on four taxa: every leaf occurs exactly once and both remaining vertices have degree three.

Sources: derived here using the binary-tree definition of Kelk, Meuwese and van Iersel,
JGAA 30 (2026), §2. -/
theorem quartetData_valid (i : Bool) : IsPhyloTree 4 (quartetData i) where
  simple := by cases i <;> decide
  isTree := by
    change (graph (quartetData false)).IsTree
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected_quartet, ?_⟩
    classical
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    decide
  length := by cases i <;> rfl
  lt := by cases i <;> decide
  nodup := by cases i <;> decide
  leaf := by cases i <;> decide
  three := by cases i <;> decide

/-- Two unrooted binary trees on taxa `0,1,2,3`: for `false` their central edge separates
`01|23`, for `true` it separates `02|13`. Both have two adjacent internal vertices; only
the leaf labels differ.

Sources: four-taxon construction derived here for Kelk, Meuwese and van Iersel, JGAA 30
(2026), §2 and Lemma 2, doi:10.7155/jgaa.v30i1.3194. -/
noncomputable def quartet (i : Bool) : UnrootedBinaryTree (Fin 4) := toTree (quartetData_valid i)

private theorem parent_quartet (i : Bool) (x : Fin 4) : (quartet i).leafParent x =
    (if x = 0 ∨ x = (if i then 2 else 1) then (0 : Fin 6) else 1) := by
  apply UnrootedBinaryTree.leafParent_eq_of_adj
  cases i <;> fin_cases x <;> first
    | exact (by decide : (graph (quartetData false)).Adj 2 0)
    | exact (by decide : (graph (quartetData false)).Adj 3 0)
    | exact (by decide : (graph (quartetData false)).Adj 4 1)
    | exact (by decide : (graph (quartetData false)).Adj 5 1)

private abbrev order : List (Fin 4) := [0, 1, 2, 3]

private theorem parents (i : Bool) : order.map (quartet i).leafParent =
    (if i then [0, 1, 0, 1] else [0, 0, 1, 1] : List (Fin 6)) := by
  cases i <;> simp only [order, List.map_cons, List.map_nil, parent_quartet] <;> rfl

private theorem chain_quartet (i : Bool) : (quartet i).IsLeafChain order := by
  refine ⟨by decide, by decide, ?_⟩
  rw [parents]
  cases i
  · change [0, 0, 1, 1].IsChain (fun u v : Fin 6 => u = v ∨ (graph (quartetData false)).Adj u v)
    decide
  · change [0, 1, 0, 1].IsChain (fun u v : Fin 6 => u = v ∨ (graph (quartetData true)).Adj u v)
    decide

private theorem not_iso_quartet : ¬ (quartet false).Iso (quartet true) := by
  rintro ⟨e, he⟩
  have h₀ := UnrootedBinaryTree.map_leafParent e he 0
  have h₁ := UnrootedBinaryTree.map_leafParent e he 1
  rw [parent_quartet, parent_quartet] at h₀ h₁
  change e (0 : Fin 6) = (0 : Fin 6) at h₀
  change e (0 : Fin 6) = (1 : Fin 6) at h₁
  exact (by decide : (0 : Fin 6) ≠ 1) (h₀.symm.trans h₁)

/-- If an indexed family of finite unrooted binary trees on a nonempty taxon type has a
one-block agreement forest on all taxa, any two of its trees are leaf-label isomorphic.

Sources: Kelk, Meuwese and van Iersel, JGAA 30 (2026), Definition 1; determination by
quartets, Semple and Steel, *Phylogenetics* (2003), Corollary 6.3.8. -/
theorem iso_of_oneBlock [Nonempty X] (T : I → UnrootedBinaryTree X)
    (h : FeasibleOn (fun i => sides (T i)) univ 1) (i j : I) : (T i).Iso (T j) := by
  obtain ⟨a⟩ := ‹Nonempty X›
  have hm := (feasibleOn_one_iff _ _).mp h ⟨a, mem_univ a⟩
  have go (u v : I) (x y z w : X) (hq : DisplaysQuartet (T u) x y z w) :
      DisplaysQuartet (T v) x y z w := by
    obtain ⟨A, hA, hx, hy, hz, hw⟩ := hq
    obtain ⟨B, hB, hab⟩ := hm u v A (side_mem hA)
    have he : A = B := Finset.ext fun t => hab t (mem_univ t)
    subst B
    have hmB : A = ∅ ∨ A = univ ∨ A ∈ edgeSplits (T v) := by simpa [sides] using hB
    rcases hmB with h₀ | h₁ | h'
    · exact absurd (h₀ ▸ hx) (notMem_empty x)
    · exact (hz (h₁ ▸ mem_univ z)).elim
    · exact ⟨A, h', hx, hy, hz, hw⟩
  exact iso_of_displaysQuartet_iff a fun x y z => ⟨go i j x y z a, go j i x y z a⟩

private abbrev kept : Finset (Fin 4) := {0, 1, 2}

private abbrev tripodSides : List (Finset (Fin 4)) :=
  [∅, univ, {0}, {1}, {2}, {0}ᶜ, {1}ᶜ, {2}ᶜ]

private theorem reduced_one : FeasibleOn (fun i => sides (quartet i)) kept 1 := by
  apply (feasibleOn_one_iff _ _).mpr
  intro _ _ j A _
  have hcover : ∀ D : Finset (Fin 4), ∃ B ∈ tripodSides, ∀ x ∈ kept, (x ∈ D ↔ x ∈ B) := by
    decide
  obtain ⟨B, hmem, htrace⟩ := hcover A
  refine ⟨B, ?_, htrace⟩
  simp only [tripodSides, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact side_mem (singleton_side _ _) |
    exact side_mem (compl_mem_edgeSplits (singleton_side _ _)) | simp [sides]

private abbrev spineDec : DecidableRel (fun u v : Fin 6 => u ≠ v) := inferInstance

private theorem spine_check (D : DecidableRel (fun u v : Fin 6 => u ≠ v)) :
    (@List.destutter (Fin 6) (· ≠ ·) D [0, 0, 1, 1]).Nodup ∧
    ¬ (@List.destutter (Fin 6) (· ≠ ·) D [0, 1, 0, 1]).Nodup := by
  rw [Subsingleton.elim D spineDec]
  decide

/-- **Backtracking changes the answer to one-block feasibility.** For the two labelled quartets
`01|23` and `02|13`, the order `0,1,2,3` passes the written consecutive-parent test in both
trees. With two trees and bound one the cutoff is three. Deleting the suffix gives a one-block
forest on the retained taxa, but no such forest exists on the full set. The simple-path test
accepts this order on the first tree and rejects it on the second.

Sources: counterexample derived here to Kelk, Meuwese and van Iersel, JGAA 30 (2026), Lemma 2
read with the literal §2 chain definition, doi:10.7155/jgaa.v30i1.3194. -/
theorem quartet_chain_counterexample :
    let xs : List (Fin 4) := [0, 1, 2, 3]
    let r := min (max 1 3) (Fintype.card Bool + 1)
    (∀ i, (quartet i).IsLeafChain xs) ∧ r = 3 ∧ r < xs.length ∧
    FeasibleOn (fun i => sides (quartet i)) (univ \ (xs.drop r).toFinset) 1 ∧
    ¬ FeasibleOn (fun i => sides (quartet i)) univ 1 ∧
    (quartet false).IsPathLeafChain xs ∧ ¬ (quartet true).IsPathLeafChain xs := by
  dsimp only
  refine ⟨chain_quartet, by decide, by decide, ?_, fun h => not_iso_quartet
    (iso_of_oneBlock quartet h false true), ⟨chain_quartet _, ?_⟩, fun h => ?_⟩
  · convert reduced_one using 1
    decide
  · rw [parents false]
    exact (spine_check _).1
  · have hp := h.2
    rw [parents true] at hp
    exact (spine_check _).2 hp

open Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness (induced)

/-- **The quartet obstruction for agreement forests as actual partitions.** The two labelled
quartets have no agreement forest with at most one part. For their induced trees on `{0,1,2}`
the indiscrete partition is a one-part agreement forest. Here agreement is the graph predicate using
quartets on each part and vertex-disjoint minimal spanning subtrees on different parts.

Sources: derived here for the unrooted forest of Kelk, Meuwese and van Iersel, JGAA 30 (2026),
Definition 1 and Lemma 2, doi:10.7155/jgaa.v30i1.3194. -/
theorem quartet_partition_obstruction :
    (¬ ∃ F : Finpartition (univ : Finset (Fin 4)), F.parts.card ≤ 1 ∧
      IsAgreementForest (quartet false) (quartet true) F) ∧
    (let Y : Finset (Fin 4) := {0, 1, 2}
     ∃ F : Finpartition (univ : Finset Y), F.parts.card = 1 ∧
       IsAgreementForest (induced (quartet false) Y (by decide))
         (induced (quartet true) Y (by decide)) F) := by
  constructor
  · rintro ⟨F, hc, hag⟩
    obtain ⟨L, hL, -⟩ := F.exists_mem (mem_univ (0 : Fin 4))
    have hfull : L = univ := eq_univ_of_forall fun x => by
      obtain ⟨M, hM, hx⟩ := F.exists_mem (mem_univ x)
      exact (card_le_one.mp hc M hM L hL) ▸ hx
    subst L
    apply not_iso_quartet
    apply iso_of_induces_iff
    intro q hq ρ hρ
    have hq₀ : (quartets : Finset (Finset (Fin 4))) = {univ} := by decide
    rw [hq₀, mem_singleton] at hq
    subst q
    have matchResolution (a b c d : Fin 4) (hd : [a, b, c, d].Nodup)
        (hall : ({a, b, c, d} : Finset (Fin 4)) = univ) :
        Induces (quartet false) univ {{a, b}, {c, d}} ↔
          Induces (quartet true) univ {{a, b}, {c, d}} := by
      have hcross : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hd
        tauto
      obtain ⟨hac, had, hbc, hbd⟩ := hcross
      rw [← hall, ← displaysQuartet_iff_induces _ hac had hbc hbd,
        ← displaysQuartet_iff_induces _ hac had hbc hbd]
      exact hag.1 _ hL a (mem_univ _) b (mem_univ _) c (mem_univ _) d (mem_univ _) hd
    have hr : resolutions (univ : Finset (Fin 4)) =
        {{{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}} := by decide
    simp only [hr, mem_insert, mem_singleton] at hρ
    rcases hρ with rfl | rfl | rfl
    · exact matchResolution 0 1 2 3 (by decide) (by decide)
    · exact matchResolution 0 2 1 3 (by decide) (by decide)
    · exact matchResolution 0 3 1 2 (by decide) (by decide)
  · let : Nonempty (↑kept) := ⟨⟨0, by decide⟩⟩
    refine ⟨Finpartition.indiscrete (univ_nonempty (α := ↑kept)).ne_empty, ?_, ?_, ?_⟩
    · rw [Finpartition.indiscrete_parts, card_singleton]
    · intro _ _ a _ b _ c _ d _ hd
      have hn : ∀ w x y z : ↑kept, ¬ [w, x, y, z].Nodup := by decide
      exact (hn a b c d hd).elim
    · intro L hL M hM hne
      simp only [Finpartition.indiscrete_parts, mem_singleton] at hL hM
      exact (hne (hL.trans hM.symm)).elim

end Phylogenetics.MultipleTreeMAF
