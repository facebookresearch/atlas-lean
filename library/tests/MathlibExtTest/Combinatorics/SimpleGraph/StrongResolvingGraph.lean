/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.StrongResolvingGraph
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

open SimpleGraph Finset

private abbrev star := starGraph (0 : Fin 4)
private def leaves : Finset (Fin 4) := {1, 2, 3}
private lemma star_leaves : univ.filter (fun x => star.degree x = 1) = leaves := by decide +kernel

-- Three minimum bases, one for each omitted leaf. Omitting the most expensive
-- leaf gives the weighted optimum, not just the minimum number of landmarks.
example (W : Finset (Fin 4)) :
    (star.IsStrongResolvingSet (W : Set _) ∧ ∀ U : Finset (Fin 4),
      star.IsStrongResolvingSet (U : Set _) → W.card ≤ U.card) ↔
      W = {1, 2} ∨ W = {1, 3} ∨ W = {2, 3} := by
  refine (tree_minimum_strong_iff star (isTree_starGraph _) W).trans ?_
  rw [star_leaves]
  exact (by decide +kernel : ∀ W : Finset (Fin 4), (∃ r ∈ leaves, W = leaves.erase r) ↔
    W = {1, 2} ∨ W = {1, 3} ∨ W = {2, 3}) W

private def cost (x : Fin 4) : ℕ := if x = 1 then 9 else if x = 2 then 4 else 1

example : star.IsStrongResolvingSet (↑({2, 3} : Finset (Fin 4)) : Set _) ∧
    (∑ x ∈ ({2, 3} : Finset (Fin 4)), cost x) = 5 ∧
    ∀ W : Finset (Fin 4), star.IsStrongResolvingSet (W : Set _) → 5 ≤ ∑ x ∈ W, cost x := by
  obtain ⟨r, lr, maxCost, feasible, _, opt⟩ :=
    tree_minimum_strong_cost star (isTree_starGraph _) cost
  rw [star_leaves] at lr maxCost feasible opt
  have only : ∀ r ∈ leaves, (∀ a ∈ leaves, cost a ≤ cost r) → r = 1 := by decide +kernel
  have eq := only r lr maxCost
  subst r; have pair : leaves.erase 1 = {2, 3} := by decide
  rw [pair] at feasible opt; exact ⟨feasible, by decide, opt⟩

-- All leaves survive any single landmark failure in the strong sense. No
-- two-landmark subset can doubly resolve the star, even if it is a strong basis.
example : (∀ x, star.IsStrongResolvingSet ((leaves : Set (Fin 4)) \ {x})) ∧
    ¬star.IsDoublyResolvingSet (↑({2, 3} : Finset (Fin 4)) : Set _) := by
  rw [← tree_doubly_iff_strong_after_erasure _ (isTree_starGraph _)]
  simp only [tree_doublyResolving_iff_leaves _ (isTree_starGraph _)]
  change (∀ ⦃i : Fin 4⦄, star.degree i = 1 → i ∈ leaves) ∧
    ¬(∀ ⦃i : Fin 4⦄, star.degree i = 1 → i ∈ ({2, 3} : Finset (Fin 4)))
  decide +kernel

private abbrev C := cycleGraph 5
private def d (i j : Fin 5) : ℕ := if i = j then 0 else if C.Adj i j then 1 else 2

private lemma metric5 (i j : Fin 5) : C.dist i j = d i j := by
  by_cases eq : i = j
  · subst j; simp [d]
  by_cases adj : C.Adj i j
  · simp [d, eq, adj, dist_eq_one_iff_adj.mpr adj]
  have common := (by decide +kernel : ∀ i j : Fin 5, i ≠ j → ¬C.Adj i j →
    ∃ t : Fin 5, C.Adj i t ∧ C.Adj j t) i j eq adj
  have ed := edist_eq_two_iff.mpr ⟨eq, adj, common⟩
  simp [dist, d, eq, adj, ed]

-- On C₅ the mutually maximally distant pairs are the nonedges at distance two.
-- Landmarks 0 and 2 doubly resolve every pair, yet do not even strongly resolve
-- 1 and 3. The tree hypothesis of the one-failure/double equivalence is essential.
private lemma maximal5 (i j : Fin 5) : C.strongResolvingGraph.Adj i j ↔ d i j = 2 := by
  change (i ≠ j ∧ (∀ v, C.Adj i v → C.dist v j ≤ C.dist i j) ∧
    ∀ v, C.Adj j v → C.dist v i ≤ C.dist j i) ↔ _
  simp_rw [metric5]; decide +revert +kernel

example : C.IsDoublyResolvingSet (↑({0, 2} : Finset (Fin 5)) : Set _) ∧
    ¬C.IsStrongResolvingSet (↑({0, 2} : Finset (Fin 5)) : Set _) := by
  constructor
  · change ∀ x y : Fin 5, x ≠ y → ∃ a ∈ ({0, 2} : Finset (Fin 5)),
      ∃ b ∈ ({0, 2} : Finset (Fin 5)), C.dist a x + C.dist b y ≠ C.dist a y + C.dist b x
    simp_rw [metric5]; decide +kernel
  · rw [isStrongResolvingSet_iff_vertexCover _ connected_cycleGraph_add_one]; intro cover
    have mem := cover ((maximal5 1 3).mpr (by decide))
    exact (by decide : ¬((1 : Fin 5) ∈ ({0, 2} : Finset _) ∨ (3 : Fin 5) ∈ ({0, 2} : Finset _))) mem

-- Removing any one vertex from the complete five-landmark deployment leaves a
-- cover, but no deployment can supply three strong witnesses for every pair.
example : (∀ w : Fin 5, C.IsStrongResolvingSet (Set.univ \ {w})) ∧
    ¬∃ W : Finset (Fin 5), ∀ x y, x ≠ y → 3 ≤ (W.filter (fun w =>
      C.dist w x + C.dist x y = C.dist w y ∨ C.dist w y + C.dist x y = C.dist w x)).card := by
  refine ⟨(strong_after_erasure_iff C connected_cycleGraph_add_one _).mpr (by simp), ?_⟩
  rintro ⟨W, h⟩
  have bound := (strong_separation_count_iff C connected_cycleGraph_add_one W 3).mp h
    1 3 ((maximal5 1 3).mpr (by decide))
  have le : (W ∩ {1, 3}).card ≤ 2 := (card_le_card inter_subset_right).trans_eq (by decide)
  omega

-- The C₅ code above distinguishes all pairs but underestimates distance. The
-- maximal pair 1,3 is at distance 2; its coordinate differences have maximum 1.
example : C.dist 1 3 = 2 ∧ ({0, 2} : Finset (Fin 5)).sup
    (fun w => Nat.dist (C.dist w 1) (C.dist w 3)) = 1 := by
  simp_rw [metric5]; decide +kernel

-- For signed costs a redundant internal landmark can be beneficial. On the
-- star its center is isolated in the strong resolving graph but a cost of -7
-- makes it profitable to include: the minimum strong cost is now -2, not 5.
private def signedCost (i : Fin 4) : ℤ := if i = 0 then -7 else cost i

example : IsLeast {z : ℤ | ∃ W : Finset (Fin 4), star.IsStrongResolvingSet (W : Set _) ∧
    ∑ w ∈ W, signedCost w = z} (-2) := by
  have check (W : Finset (Fin 4)) : star.IsStrongResolvingSet (W : Set _) ↔
      ∀ a ∈ leaves, ∀ b ∈ leaves, a ≠ b → a ∈ W ∨ b ∈ W := by
    rw [isStrongResolvingSet_iff_vertexCover _ (isTree_starGraph _).connected]
    change (∀ ⦃a b : Fin 4⦄, star.strongResolvingGraph.Adj a b → a ∈ W ∨ b ∈ W) ↔ _
    simp_rw [strongResolvingGraph_tree_adj _ (isTree_starGraph _)]; decide +revert +kernel
  constructor
  · exact ⟨{0, 2, 3}, (check _).mpr (by decide +kernel), by decide⟩
  · rintro z ⟨W, hw, rfl⟩
    exact (by decide +kernel : ∀ W : Finset (Fin 4),
      (∀ a ∈ leaves, ∀ b ∈ leaves, a ≠ b → a ∈ W ∨ b ∈ W) → -2 ≤ ∑ w ∈ W, signedCost w) W
      ((check W).mp hw)
