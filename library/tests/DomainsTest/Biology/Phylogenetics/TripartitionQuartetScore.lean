/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM
public import Domains.Biology.Phylogenetics.TripartitionQuartetScore
import all Domains.Biology.Phylogenetics.TripartitionQuartetScore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for scoring a tripartition against a polytomy

* A node with no parts (`d = 0`): the score is `0` and no four-taxon set is induced in the same
  way.
* Four taxa `0, 1, 2, 3`, the tripartition `({0, 1} | {2} | {3})` and the node with the same three
  parts: the score is `1`, the only four-taxon set induced in the same way is `{0, 1, 2, 3}`, and
  the number of such sets is `1`.
* The memory input of that example, and a program that halts at once: its final memory is the
  input, whose cell `0` holds `3`, not the score `1`.
* A node of degree `4` on six taxa: the score is `2`, the closed form on its numbers `a_i`, `b_i`,
  `c_i` is `2`, and exactly two four-taxon sets are induced in the same way.
* The weight of the tripartition on four taxa against two nodes filed under one gene-tree label,
  with scores `1` and `0`.
* Rooted gene trees given by their clusters: the parts at the root of the tree on two taxa, the
  weight against no gene tree, and the memory input of a tripartition with no gene tree.
-/

public section

open Finset Domains.Biology.Phylogenetics.TripartitionQuartetScore
open Cslib.Bioinformatics.Phylogenetics.Splits (quartets)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (children mem_children)

namespace DomainsTest.Biology.Phylogenetics.TripartitionQuartetScore

/-! ### A node with no parts -/

/-- For a node with no parts (`d = 0`) and any sets `A`, `B`, `C` of the taxa `0, 1, 2, 3`, the
score is `0` and no four-taxon set is induced in the same way. -/
example (A B C : Finset (Fin 4)) :
    quartetIntersectionScore A B C (![] : Fin 0 → Finset (Fin 4)) = 0 ∧
      sharedQuartets A B C (![] : Fin 0 → Finset (Fin 4)) = ∅ := by
  refine ⟨by simp [quartetIntersectionScore], ?_⟩
  ext q
  simp [sharedQuartets, InducesQuartet]

/-! ### A node with the same parts as the tripartition -/

theorem score_sameParts :
    quartetIntersectionScore ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 1}, {2}, {3}] = 1 := by
  have ha : ∀ i, #(({0, 1} : Finset (Fin 4)) ∩ ![{0, 1}, {2}, {3}] i) = ![2, 0, 0] i := by
    decide
  have hb : ∀ i, #(({2} : Finset (Fin 4)) ∩ ![{0, 1}, {2}, {3}] i) = ![0, 1, 0] i := by decide
  have hc : ∀ i, #(({3} : Finset (Fin 4)) ∩ ![{0, 1}, {2}, {3}] i) = ![0, 0, 1] i := by decide
  simp only [quartetIntersectionScore, ha, hb, hc, ← filter_ne', filter_filter, sum_filter,
    Fin.sum_univ_three]
  norm_num

/-- The topology `01 | 23` is induced by the node through the pair `0, 1`. -/
example : InducesQuartet ![({0, 1} : Finset (Fin 4)), {2}, {3}] 0 1 2 3 :=
  ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem sharedQuartets_sameParts :
    sharedQuartets ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 1}, {2}, {3}] = {univ} := by
  ext q
  simp only [sharedQuartets, mem_filter, quartets, mem_powersetCard, mem_singleton]
  constructor
  · rintro ⟨⟨-, h4⟩, -⟩
    exact eq_univ_of_card q (by simpa using h4)
  · rintro rfl
    exact ⟨⟨subset_univ _, by simp⟩, 0, 1, 2, 3, by decide,
      ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- For the example, the score equals the number of four-taxon sets induced in the same way. -/
example : quartetIntersectionScore ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 1}, {2}, {3}] =
    #(sharedQuartets ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 1}, {2}, {3}]) := by
  rw [score_sameParts, sharedQuartets_sameParts, card_singleton, Nat.cast_one]

/-- Exactly one four-taxon set is induced in the same way by the tripartition and the node of the
example. -/
example : #(sharedQuartets ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 1}, {2}, {3}]) = 1 := by
  have hM : Pairwise (Function.onFun Disjoint ![({0, 1} : Finset (Fin 4)), {2}, {3}]) := by
    have h : ∀ i j : Fin 3, i ≠ j →
        Disjoint (![({0, 1} : Finset (Fin 4)), {2}, {3}] i) (![{0, 1}, {2}, {3}] j) := by
      decide
    exact h
  have h := (quartetIntersectionScore_eq_card_and_closed_form (A := ({0, 1} : Finset (Fin 4)))
    (B := {2}) (C := {3}) (by decide) (by decide) (by decide) hM).2.1
  rw [score_sameParts] at h
  exact_mod_cast h.symm

/-! ### The memory input and a program that halts at once -/

/-- In the memory input of the example, cell `0` holds `d = 3` and cells `1` to `9` hold the
numbers `2, 0, 0`, `0, 1, 0` and `0, 0, 1` of the three parts. -/
example : (List.range 10).map
      (ramInput ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 1}, {2}, {3}]) =
    [3, 2, 0, 0, 0, 1, 0, 0, 0, 1] := by
  simp [ramInput, List.range_succ]

/-- For every budget of at least one step, the program that halts at once ends on the memory input
of the example, which does not hold the score in cell `0`. -/
example (t : ℕ) :
    Cslib.Computability.RealExpRAM.run [.halt] (t + 1) 0
        (ramInput ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 1}, {2}, {3}]) =
      some (ramInput ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 1}, {2}, {3}]) ∧
    ¬ OutputsScore ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 1}, {2}, {3}]
      (ramInput ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 1}, {2}, {3}]) := by
  refine ⟨by simp [Cslib.Computability.RealExpRAM.run], ?_⟩
  rw [OutputsScore, score_sameParts]
  norm_num [ramInput]

/-! ### A node of degree four -/

theorem score_degreeFour : quartetIntersectionScore ({0, 1, 2} : Finset (Fin 6)) {3, 4} {5}
    ![{0, 1}, {2, 3}, {4}, {5}] = 2 := by
  have ha : ∀ i, #(({0, 1, 2} : Finset (Fin 6)) ∩ ![{0, 1}, {2, 3}, {4}, {5}] i) =
      ![2, 1, 0, 0] i := by decide
  have hb : ∀ i, #(({3, 4} : Finset (Fin 6)) ∩ ![{0, 1}, {2, 3}, {4}, {5}] i) =
      ![0, 1, 1, 0] i := by decide
  have hc : ∀ i, #(({5} : Finset (Fin 6)) ∩ ![{0, 1}, {2, 3}, {4}, {5}] i) =
      ![0, 0, 0, 1] i := by decide
  simp only [quartetIntersectionScore, ha, hb, hc, ← filter_ne', filter_filter, sum_filter,
    Fin.sum_univ_four]
  norm_num

/-- The closed form, evaluated on the numbers `a_i`, `b_i`, `c_i` of the degree-four node, is
`2`. -/
example :
    let a := fun i => #(({0, 1, 2} : Finset (Fin 6)) ∩ ![{0, 1}, {2, 3}, {4}, {5}] i)
    let b := fun i => #(({3, 4} : Finset (Fin 6)) ∩ ![{0, 1}, {2, 3}, {4}, {5}] i)
    let c := fun i => #(({5} : Finset (Fin 6)) ∩ ![{0, 1}, {2, 3}, {4}, {5}] i)
    ∑ i, ((a i).choose 2 : ℚ) * ((∑ j, (b j : ℚ) - b i) * (∑ j, (c j : ℚ) - c i) -
        ∑ j, (b j : ℚ) * c j + b i * c i) +
      ∑ i, ((b i).choose 2 : ℚ) * ((∑ j, (a j : ℚ) - a i) * (∑ j, (c j : ℚ) - c i) -
        ∑ j, (a j : ℚ) * c j + a i * c i) +
      ∑ i, ((c i).choose 2 : ℚ) * ((∑ j, (a j : ℚ) - a i) * (∑ j, (b j : ℚ) - b i) -
        ∑ j, (a j : ℚ) * b j + a i * b i) = 2 := by
  intro a b c
  have ha : a = ![2, 1, 0, 0] := by decide
  have hb : b = ![0, 1, 1, 0] := by decide
  have hc : c = ![0, 0, 0, 1] := by decide
  rw [ha, hb, hc]
  simp only [Fin.sum_univ_four]
  norm_num

/-- Exactly two four-taxon sets are induced in the same way by the tripartition
`({0, 1, 2} | {3, 4} | {5})` and the node with parts `{0, 1}`, `{2, 3}`, `{4}`, `{5}`. -/
example : #(sharedQuartets ({0, 1, 2} : Finset (Fin 6)) {3, 4} {5}
    ![{0, 1}, {2, 3}, {4}, {5}]) = 2 := by
  have hM : Pairwise (Function.onFun Disjoint ![({0, 1} : Finset (Fin 6)), {2, 3}, {4}, {5}]) := by
    have h : ∀ i j : Fin 4, i ≠ j → Disjoint (![({0, 1} : Finset (Fin 6)), {2, 3}, {4}, {5}] i)
        (![{0, 1}, {2, 3}, {4}, {5}] j) := by
      decide
    exact h
  have h := (quartetIntersectionScore_eq_card_and_closed_form
    (A := ({0, 1, 2} : Finset (Fin 6))) (B := {3, 4}) (C := {5}) (by decide) (by decide)
    (by decide) hM).2.1
  rw [score_degreeFour] at h
  exact_mod_cast h.symm

/-! ### The weight against two nodes -/

/-- The score of the tripartition `({0, 1} | {2} | {3})` and the node with parts `{0, 2}`, `{1}`,
`{3}` is `0`. -/
theorem score_crossedParts :
    quartetIntersectionScore ({0, 1} : Finset (Fin 4)) {2} {3} ![{0, 2}, {1}, {3}] = 0 := by
  have ha : ∀ i, #(({0, 1} : Finset (Fin 4)) ∩ ![{0, 2}, {1}, {3}] i) = ![1, 1, 0] i := by
    decide
  have hb : ∀ i, #(({2} : Finset (Fin 4)) ∩ ![{0, 2}, {1}, {3}] i) = ![1, 0, 0] i := by decide
  have hc : ∀ i, #(({3} : Finset (Fin 4)) ∩ ![{0, 2}, {1}, {3}] i) = ![0, 0, 1] i := by decide
  simp only [quartetIntersectionScore, ha, hb, hc, ← filter_ne', filter_filter, sum_filter,
    Fin.sum_univ_three]
  norm_num

/-- Against the nodes with parts `{0, 1}`, `{2}`, `{3}` and `{0, 2}`, `{1}`, `{3}`, filed under one
gene-tree label, the weight of the tripartition `({0, 1} | {2} | {3})` is `1 / 2`. -/
example : tripartitionWeight {()} (fun _ => (univ : Finset (Fin 2))) (fun _ => 3)
    ![![{0, 1}, {2}, {3}], ![{0, 2}, {1}, {3}]] ({0, 1} : Finset (Fin 4)) {2} {3} = 1 / 2 := by
  simp only [tripartitionWeight, sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, score_sameParts, score_crossedParts]
  norm_num

/-! ### Rooted gene trees given by their clusters -/

/-- In the gene tree on the taxa `0, 1` with clusters `{0, 1}`, `{0}` and `{1}`, the parts at the
root `{0, 1}` are `{0}` and `{1}`. -/
example : nodeParts ({0, 1} : Finset (Fin 2)) {{0, 1}, {0}, {1}} {0, 1} = {{0}, {1}} := by
  simp only [nodeParts_def, ↓reduceIte]
  ext D
  rw [mem_children]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨rfl | rfl | rfl, hD, -⟩
    · exact absurd hD (lt_irrefl _)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> decide

/-- For any sets `A`, `B`, `C` of the taxa `0, 1, 2`, the weight against no gene tree (`k = 0`) is
`0`. -/
example (A B C : Finset (Fin 3)) :
    forestWeight A B C (![] : Fin 0 → Finset (Fin 3)) ![] = 0 := by
  simp [forestWeight_def, tripartitionWeight_def]

/-- With no gene tree (`k = 0`), a memory holding `n = 1` in cell `64`, `k = 0` in cell `65` and
the label `1` in cell `66` encodes the tripartition `({0} | ∅ | ∅)` of the single taxon `0`. -/
example (mem : ℕ → ℝ) (h64 : mem 64 = 1) (h65 : mem 65 = 0) (h66 : mem 66 = 1) :
    EncodesForest mem ({0} : Finset (Fin 1)) ∅ ∅ (![] : Fin 0 → Finset (Fin 1)) ![] := by
  rw [encodesForest_iff]
  refine ⟨by simpa using h64, by simpa using h65, fun x => ?_, fun g => g.elim0⟩
  fin_cases x
  simpa using h66

end DomainsTest.Biology.Phylogenetics.TripartitionQuartetScore
