/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.GeneNetworks.KShortestPseudoTree
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the k-shortest-paths pseudo tree

The digraph `G` on `Fin 5` has the source `0`, edges `0 → 1`, `1 → 2`, `1 → 3`, `3 → 2` and
`2 → 1` of length `1`, and edges `0 → 4` and `4 → 2` of length `5`.

* The simple paths from `0` to `2` are `[0, 1, 2]`, `[0, 1, 3, 2]` and `[0, 4, 2]` (lengths 2, 3
  and 10), and those to `1` are `[0, 1]` and `[0, 4, 2, 1]` (lengths 1 and 11).
* For `k = 2` the path `[0, 4, 2, 1]` is a top-2 path to `1`, and its prefix `[0, 4, 2]` is a dummy
  node of the pseudo tree: two simple paths to `2` are shorter. So dummy nodes occur.
* For `k = 2` the tree node `[0, 1, 2]` is a path node, and the root `[0]` is neither a path node
  nor a dummy node.
* The top-2 paths to `2` are `[0, 1, 2]` and `[0, 1, 3, 2]`; each meets the suffix `[2, 1]` of
  `[0, 4, 2, 1]` at the vertex `1`, and neither is a prefix of a top-2 path to `1`, so in the
  dummy-node structure only the first alternative holds here.
* Merging `[0, 1, 3]` into the trie `{[0], [0, 1], [0, 1, 2]}` shares the longest common prefix
  `[0, 1]` and adds the single node `[0, 1, 3]`.
-/

namespace Cslib.Bioinformatics.GeneNetworks.KShortestPseudoTree.Test

open Cslib.Bioinformatics.GeneNetworks.KShortestPseudoTree

def edges : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (1, 3), (3, 2), (2, 1), (0, 4), (4, 2)]

def G : Digraph (Fin 5) := ⟨fun u v => (u, v) ∈ edges⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable ((u, v) ∈ edges))

instance (s a : Fin 5) : DecidablePred (IsSimplePath G s a) := fun _ =>
  decidable_of_iff _ isSimplePath_iff.symm

noncomputable def d (u v : Fin 5) : ℝ := if (u, v) = (0, 4) ∨ (u, v) = (4, 2) then 5 else 1

-- All lists of length at most `n` over `Fin 5`.
def allLists : ℕ → List (List (Fin 5))
  | 0 => [[]]
  | n + 1 => [] :: (List.finRange 5).flatMap fun a => (allLists n).map (a :: ·)

theorem mem_allLists : ∀ (n : ℕ) (l : List (Fin 5)), l.length ≤ n → l ∈ allLists n
  | 0, [], _ => by simp [allLists]
  | n + 1, [], _ => by simp [allLists]
  | n + 1, a :: l, h => by
    simp only [allLists, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap,
      List.mem_finRange, List.mem_map, List.cons.injEq, true_and]
    exact ⟨a, l, mem_allLists n l (by simpa using h), rfl, rfl⟩

theorem simplePaths_two : simplePaths G 0 2 = {[0, 1, 2], [0, 1, 3, 2], [0, 4, 2]} := by
  have key : ∀ l ∈ allLists 5,
      IsSimplePath G 0 2 l → l ∈ [[0, 1, 2], [0, 1, 3, 2], [0, 4, 2]] := by
    decide +kernel
  ext p
  rw [mem_simplePaths]
  constructor
  · intro hp
    have hlen : p.length ≤ 5 := by simpa using hp.nodup.length_le_card
    simpa using key p (mem_allLists 5 p hlen) hp
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide

theorem simplePaths_one : simplePaths G 0 1 = {[0, 1], [0, 4, 2, 1]} := by
  have key : ∀ l ∈ allLists 5, IsSimplePath G 0 1 l → l ∈ [[0, 1], [0, 4, 2, 1]] := by
    decide +kernel
  ext p
  rw [mem_simplePaths]
  constructor
  · intro hp
    have hlen : p.length ≤ 5 := by simpa using hp.nodup.length_le_card
    simpa using key p (mem_allLists 5 p hlen) hp
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide

theorem pathLength_examples :
    pathLength d [0, 1, 2] = 2 ∧ pathLength d [0, 1, 3, 2] = 3 ∧ pathLength d [0, 4, 2] = 10 ∧
      pathLength d [0, 1] = 1 ∧ pathLength d [0, 4, 2, 1] = 11 := by
  simp [pathLength, d]
  norm_num

theorem mem_topPaths_one_path : [0, 4, 2, 1] ∈ topPaths G d 0 2 1 := by
  rw [mem_topPaths, simplePaths_one]
  refine ⟨by simp, ?_⟩
  have hsub : shorterPaths G d 0 1 [0, 4, 2, 1] ⊆ {[0, 1]} := by
    intro q hq
    rw [mem_shorterPaths, simplePaths_one] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    obtain ⟨rfl | rfl, hlt⟩ := hq
    · rfl
    · exact absurd hlt (lt_irrefl _)
  exact (Finset.card_le_card hsub).trans_lt (by simp)

theorem notMem_topPaths_prefix : [0, 4, 2] ∉ topPaths G d 0 2 2 := by
  obtain ⟨h1, h2, h3, -, -⟩ := pathLength_examples
  rw [mem_topPaths, not_and, not_lt]
  intro _
  have hsub : ({[0, 1, 2], [0, 1, 3, 2]} : Finset (List (Fin 5))) ⊆
      shorterPaths G d 0 2 [0, 4, 2] := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rw [mem_shorterPaths, simplePaths_two]
    rcases hq with rfl | rfl
    · exact ⟨by simp, by rw [h1, h3]; norm_num⟩
    · exact ⟨by simp, by rw [h2, h3]; norm_num⟩
  exact (by decide : ({[0, 1, 2], [0, 1, 3, 2]} : Finset (List (Fin 5))).card = 2) ▸
    Finset.card_le_card hsub

/-- The prefix `[0, 4, 2]` of the top-2 path `[0, 4, 2, 1]` is a dummy node. -/
theorem isDummyNode_example : IsDummyNode G d 0 2 [0, 4, 2] := by
  refine ⟨mem_pseudoTree.mpr (Or.inr ⟨1, by decide, [0, 4, 2, 1], mem_topPaths_one_path,
    by simp, ⟨[1], rfl⟩⟩), by simp, 2, rfl, notMem_topPaths_prefix⟩

theorem topPaths_two : topPaths G d 0 2 2 = {[0, 1, 2], [0, 1, 3, 2]} := by
  obtain ⟨h1, h2, h3, -, -⟩ := pathLength_examples
  ext p
  constructor
  · intro hp
    have hp' := topPaths_subset_simplePaths hp
    rw [simplePaths_two] at hp'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
    rcases hp' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp notMem_topPaths_prefix
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_topPaths, simplePaths_two]
    refine ⟨by rcases hp with rfl | rfl <;> simp, ?_⟩
    have hsub : shorterPaths G d 0 2 p ⊆ {[0, 1, 2]} := by
      intro q hq
      rw [mem_shorterPaths, simplePaths_two] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
      obtain ⟨hq1, hlt⟩ := hq
      rcases hp with rfl | rfl <;> rcases hq1 with rfl | rfl | rfl <;>
        first
        | rfl
        | (simp only [h1, h2, h3] at hlt; norm_num at hlt)
    exact (Finset.card_le_card hsub).trans_lt (by simp)

/-- The tree node `[0, 1, 2]` is a path node for `k = 2`: it is a top-2 path to `2`. -/
theorem isPathNode_012_at_two : IsPathNode G d 0 2 [0, 1, 2] :=
  isPathNode_iff.mpr ⟨2, by decide, by rw [topPaths_two]; simp⟩

/-- The root `[0]` is not a path node. -/
theorem root_not_isPathNode_at_two : ¬ IsPathNode G d 0 2 [0] := fun h => h.2.1 rfl

/-- The root `[0]` is not a dummy node, although it is a tree node. -/
theorem root_not_isDummyNode_at_two :
    [0] ∈ pseudoTree G d 0 2 ∧ ¬ IsDummyNode G d 0 2 [0] :=
  ⟨singleton_mem_pseudoTree, fun h => h.2.1 rfl⟩

/-- In the dummy-node structure for this dummy node, every top-2 path to `2` meets the suffix
`[2, 1]` at a vertex other than `2`, and none is a prefix of a top-2 path to `1`. -/
theorem dummy_structure_example :
    ∀ Q ∈ topPaths G d 0 2 2, (∃ x ∈ Q, x ≠ 2 ∧ x ∈ [2, 1]) ∧
      ¬ ∃ R ∈ topPaths G d 0 2 1, Q <+: R := by
  intro Q hQ
  rw [topPaths_two] at hQ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
  refine ⟨by rcases hQ with rfl | rfl <;> decide, ?_⟩
  rintro ⟨R, hR, hQR⟩
  have hR' := topPaths_subset_simplePaths hR
  rw [simplePaths_one] at hR'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR'
  rcases hQ with rfl | rfl <;> rcases hR' with rfl | rfl <;> simp at hQR

/-- Merging `[0, 1, 3]` into `{[0], [0, 1], [0, 1, 2]}` adds only `[0, 1, 3]`. -/
theorem mergePath_example :
    mergePath ({[0], [0, 1], [0, 1, 2]} : Finset (List (Fin 5))) [0, 1, 3] =
      {[0], [0, 1], [0, 1, 2], [0, 1, 3]} := by
  decide

end Cslib.Bioinformatics.GeneNetworks.KShortestPseudoTree.Test
