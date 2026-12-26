/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CommunityDistance
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the community distance

The test tree is the star on `Fin 3` with center `0`, rooted at its center, with weight `1` on
the edge `s(0, 1)` and `2` on the edge `s(0, 2)`.

* Its tips are `1` and `2`, and the path cost between them is `1 + 2 = 3`.
* `communityDistance` of the samples `{1}` and `{2}` is `3`.
* `expected_communityDistance` for two samples of one tip: the tips form one unordered pair, so
  the expected community distance is `2 / 2² · 3 = 3/2`. The same value is computed directly as
  the average of the four community distances `0, 3, 3, 0`.
-/

namespace DomainsTest.Biology.Phylogenetics.CommunityDistance

open WantedExt.Biology.CommunityDistanceWanted
open Domains.Biology.Phylogenetics.CommunityDistance
open SimpleGraph
open scoped BigOperators

/-- The test tree: the star on `Fin 3` with center `0`. -/
private abbrev testTree : SimpleGraph (Fin 3) := starGraph 0

private theorem testIsTree : testTree.IsTree := isTree_starGraph 0

/-- Test weights: `1` on `s(0, 1)`, `2` on `s(0, 2)`, and `0` elsewhere. -/
private def testWeight (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 1 else if e = s(0, 2) then 2 else 0

private theorem testWeight_pos : ∀ e ∈ testTree.edgeSet, 0 < testWeight e := by
  intro e he
  induction e using Sym2.ind with
  | mk x y =>
    rw [mem_edgeSet, starGraph_adj] at he
    fin_cases x <;> fin_cases y <;> simp_all [testWeight]

private theorem testTips : tips testTree 0 = {1, 2} := by
  -- `tips` counts degrees with its own instances; the degrees do not depend on them.
  have h0 : ∀ inst : Fintype (testTree.neighborSet 0), @degree _ testTree 0 inst = 2 := by
    intro inst
    convert degree_starGraph_center (V := Fin 3) (r := 0)
    simp
  have h1 : ∀ inst : Fintype (testTree.neighborSet 1), @degree _ testTree 1 inst = 1 := by
    intro inst
    convert degree_starGraph_of_ne_center (V := Fin 3) (r := 0) (v := 1) (by decide)
  have h2 : ∀ inst : Fintype (testTree.neighborSet 2), @degree _ testTree 2 inst = 1 := by
    intro inst
    convert degree_starGraph_of_ne_center (V := Fin 3) (r := 0) (v := 2) (by decide)
  ext v
  simp only [tips, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases v
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    rw [h0]
    decide
  · simp only [Fin.mk_one, Fin.isValue]
    rw [ite_eq_right (by decide), h1]
    decide
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [ite_eq_right (by decide), h2]
    decide

private theorem testCost_self (u : Fin 3) : cost testTree testIsTree testWeight u u = 0 := by
  unfold cost
  exact ite_eq_left rfl

private theorem testCost12 : cost testTree testIsTree testWeight 1 2 = 3 := by
  let p : testTree.Walk 1 2 :=
    Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1))
      (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)) Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    decide
  unfold cost
  rw [ite_eq_right (by decide),
    (testIsTree.existsUnique_path 1 2).unique (testIsTree.existsUnique_path 1 2).exists.choose_spec
      hp]
  simp [p, testWeight]
  norm_num

private theorem testCost21 : cost testTree testIsTree testWeight 2 1 = 3 := by
  let p : testTree.Walk 2 1 :=
    Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 2))
      (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1)) Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    decide
  unfold cost
  rw [ite_eq_right (by decide),
    (testIsTree.existsUnique_path 2 1).unique (testIsTree.existsUnique_path 2 1).exists.choose_spec
      hp]
  simp [p, testWeight]
  norm_num

/-- The samples `{1}` and `{2}` have community distance `cost(1, 2) / (1 · 1) = 3`. -/
example :
    (communityDistance testTree testIsTree 0 testWeight testWeight_pos (tips testTree 0) {1} {2}
      rfl (by rw [testTips]; decide) (by rw [testTips]; decide) (Finset.singleton_nonempty 1)
      (Finset.singleton_nonempty 2) 1 1 rfl rfl).val = 3 := by
  rw [Subtype.prop (communityDistance testTree testIsTree 0 testWeight testWeight_pos
    (tips testTree 0) {1} {2} rfl (by rw [testTips]; decide) (by rw [testTips]; decide)
    (Finset.singleton_nonempty 1) (Finset.singleton_nonempty 2) 1 1 rfl rfl),
    Finset.sum_singleton, Finset.sum_singleton, testCost12]
  norm_num

/-- `expected_communityDistance` for two samples of one tip: the tips `1` and `2` form the only
unordered pair of distinct tips, so the expected community distance is
`2 / 2² · cost(1, 2) = 3/2`. -/
example :
    𝔼 A ∈ ((tips testTree 0).powersetCard 1).attach,
      𝔼 B ∈ ((tips testTree 0).powersetCard 1).attach,
        (communityDistance testTree testIsTree 0 testWeight testWeight_pos (tips testTree 0) A B
          rfl (Finset.mem_powersetCard.1 A.2).1 (Finset.mem_powersetCard.1 B.2).1
          (Finset.card_pos.1 (Nat.lt_of_lt_of_eq one_pos (Finset.mem_powersetCard.1 A.2).2.symm))
          (Finset.card_pos.1 (Nat.lt_of_lt_of_eq one_pos (Finset.mem_powersetCard.1 B.2).2.symm))
          1 1 (Finset.mem_powersetCard.1 A.2).2 (Finset.mem_powersetCard.1 B.2).2).val =
      3 / 2 := by
  obtain ⟨hsymm, h⟩ := expected_communityDistance testTree testIsTree 0 testWeight testWeight_pos
    one_pos (by rw [testTips]; decide) one_pos (by rw [testTips]; decide)
  rw [h]
  have hpairs : ((tips testTree 0).sym2.filter fun e => ¬ e.IsDiag) = {s(1, 2)} := by
    rw [testTips]
    decide
  rw [hpairs, Finset.sum_singleton, Sym2.lift_mk]
  dsimp only
  rw [testCost12, testTips]
  norm_num

-- An expectation over an attached set of samples is the expectation over the samples.
private theorem testExpect_attach (P : Finset (Finset (Fin 3))) (F : Finset (Fin 3) → ℝ) :
    𝔼 A ∈ P.attach, F A = 𝔼 A ∈ P, F A := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_attach,
    Finset.sum_attach P F]

/-- The same expectation computed directly from the definition: the four pairs of one-tip
samples have community distances `0`, `3`, `3` and `0`, with average `3/2`. -/
example :
    𝔼 A ∈ ((tips testTree 0).powersetCard 1).attach,
      𝔼 B ∈ ((tips testTree 0).powersetCard 1).attach,
        (communityDistance testTree testIsTree 0 testWeight testWeight_pos (tips testTree 0) A B
          rfl (Finset.mem_powersetCard.1 A.2).1 (Finset.mem_powersetCard.1 B.2).1
          (Finset.card_pos.1 (Nat.lt_of_lt_of_eq one_pos (Finset.mem_powersetCard.1 A.2).2.symm))
          (Finset.card_pos.1 (Nat.lt_of_lt_of_eq one_pos (Finset.mem_powersetCard.1 B.2).2.symm))
          1 1 (Finset.mem_powersetCard.1 A.2).2 (Finset.mem_powersetCard.1 B.2).2).val =
      3 / 2 := by
  have hval : ∀ (A B : Finset (Fin 3)) (hA : A ⊆ tips testTree 0) (hB : B ⊆ tips testTree 0)
      (hAn : A.Nonempty) (hBn : B.Nonempty) (ha : A.card = 1) (hb : B.card = 1),
      (communityDistance testTree testIsTree 0 testWeight testWeight_pos (tips testTree 0) A B rfl
        hA hB hAn hBn 1 1 ha hb).val =
        (∑ u ∈ A, ∑ v ∈ B, cost testTree testIsTree testWeight u v) /
          (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) :=
    fun A B hA hB hAn hBn ha hb =>
      (communityDistance testTree testIsTree 0 testWeight testWeight_pos (tips testTree 0) A B rfl
        hA hB hAn hBn 1 1 ha hb).2
  simp only [hval]
  have hinner : ∀ A : Finset (Fin 3),
      𝔼 B ∈ ((tips testTree 0).powersetCard 1).attach,
          (∑ u ∈ A, ∑ v ∈ ↑B, cost testTree testIsTree testWeight u v) /
            (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) =
        𝔼 B ∈ (tips testTree 0).powersetCard 1,
          (∑ u ∈ A, ∑ v ∈ B, cost testTree testIsTree testWeight u v) /
            (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) :=
    fun A => testExpect_attach _
      (fun B => (∑ u ∈ A, ∑ v ∈ B, cost testTree testIsTree testWeight u v) /
        (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)))
  simp only [hinner]
  rw [testExpect_attach _ (fun A => 𝔼 B ∈ (tips testTree 0).powersetCard 1,
    (∑ u ∈ A, ∑ v ∈ B, cost testTree testIsTree testWeight u v) / (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)))]
  have hP : (tips testTree 0).powersetCard 1 = {{1}, {2}} := by
    rw [testTips]
    decide
  have hn : ({1} : Finset (Fin 3)) ∉ ({{2}} : Finset (Finset (Fin 3))) := by decide
  have hcard : ({{1}, {2}} : Finset (Finset (Fin 3))).card = 2 := by decide
  rw [hP]
  simp only [Finset.expect_eq_sum_div_card, Finset.sum_insert hn, Finset.sum_singleton, hcard,
    testCost_self, testCost12, testCost21]
  norm_num

end DomainsTest.Biology.Phylogenetics.CommunityDistance
