/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TreeDiet
public import Mathlib.Data.Fin.VecNotation

/-! Tests for the tree-diet problem and its coloring dynamic program.

The main example `T` is the path `0 → 1 → 2` with bags `∅`, `{0, 1, 2}` and `{1, 2}`, a
tree-decomposition of width `2` of the triangle `⊤` on `Fin 3`. The bags `∅`, `{0, 1}` and
`{1, 2}` form a `1`-tree-diet losing the edge `s(0, 2)`; the coloring `col` (`0, 1` green and `2`
orange at node `1`, then `1, 2` green at node `2`) is the matching valid coloring. The second
example `P` is the edge `⊤` on `Fin 2` with the path `0 → 1` and bags `∅`, `{0, 1}`, where the
dynamic program returns `1` for the target width `1` and `0` for the target width `0`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.TreeDiet

open Domains.Biology.ComputationalBiology.TreeDiet RootedBagTree

/-- The path `0 → 1 → 2` with bags `∅`, `{0, 1, 2}` and `{1, 2}`. -/
abbrev T : RootedBagTree (Fin 3) where
  n := 2
  parent := ![0, 0, 1]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![∅, {0, 1, 2}, {1, 2}]

/-- The star with root `0` and leaves `1`, `2`, with vertex `0` in both leaves only. -/
abbrev S : RootedBagTree (Fin 3) where
  n := 2
  parent := ![0, 0, 0]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![∅, {0}, {0}]

/-- The `1`-tree-diet of `T` keeping `{0, 1}` and `{1, 2}`. -/
def b : Fin 3 → Finset (Fin 3) := ![∅, {0, 1}, {1, 2}]

/-- The valid coloring matching `b`. -/
def col : Fin 3 → Fin 3 → Color :=
  ![fun _ => .red, ![.green, .green, .orange], ![.red, .green, .green]]

/-- `col` with vertex `2` red at node `2`, breaking (R4) at node `1`. -/
def colR4 : Fin 3 → Fin 3 → Color :=
  ![fun _ => .red, ![.green, .green, .orange], ![.red, .green, .red]]

/-- `col` with vertex `0` red at node `1`, breaking (R1). -/
def colR1 : Fin 3 → Fin 3 → Color :=
  ![fun _ => .red, ![.red, .green, .orange], ![.red, .green, .green]]

/-- `col` with vertex `1` orange at node `2` after green at node `1`, breaking (R2). -/
def colR2 : Fin 3 → Fin 3 → Color :=
  ![fun _ => .red, ![.green, .green, .orange], ![.red, .orange, .green]]

/-- `col` with vertex `1` red at node `1` and green at node `2`, breaking (R1) and (R3). -/
def colR3 : Fin 3 → Fin 3 → Color :=
  ![fun _ => .red, ![.green, .red, .orange], ![.red, .green, .green]]

/-! ### Trees, decompositions and diets -/

example : T.children 0 = {1} ∧ T.children 1 = {2} ∧ T.children 2 = ∅ := by decide +kernel
example : (2 : Fin 3) ∉ T.children 0 := by decide +kernel
example : T.childrenWith 1 1 = {2} ∧ T.childrenWith 1 0 = ∅ := by decide +kernel
example : T.subtree 1 = {1, 2} ∧ T.subtree 0 = Finset.univ := by decide +kernel
example : (0 : Fin 3) ∉ T.subtree 1 := by decide +kernel
example : (T.withBags b).bag 1 = {0, 1} ∧ (T.withBags b).parent 2 = 1 := by decide +kernel

example : T.IsConnectedOccurrences := by decide +kernel
example : ¬S.IsConnectedOccurrences := by decide +kernel

example : T.IsTreeDecompositionOf ⊤ := by decide +kernel
example : ¬(T.withBags fun _ => ∅).IsTreeDecompositionOf ⊤ := by decide +kernel

example : T.visibleEdges ⊤ = (⊤ : SimpleGraph (Fin 3)).edgeFinset ∧ T.lostEdges ⊤ = ∅ := by
  decide +kernel
example : (T.withBags b).lostEdges ⊤ = {s(0, 2)} ∧
    (T.withBags b).visibleEdges ⊤ = {s(0, 1), s(1, 2)} := by
  decide +kernel

example : T.maxBagCard = 3 ∧ T.width = 2 := by decide +kernel
example : (T.withBags b).width = 1 ∧ (T.withBags fun _ => ∅).width = -1 := by decide +kernel

example : T.IsTreeDiet b := by decide +kernel
example : ¬T.IsTreeDiet ![∅, {0, 1}, {0}] := by decide +kernel

example : T.IsDTreeDiet 1 b := by decide +kernel
example : ¬T.IsDTreeDiet 1 T.bag := by decide +kernel
example : T.IsDTreeDiet 3 fun _ => ∅ := by decide +kernel
example : ¬T.IsDTreeDiet 4 fun _ => ∅ := by decide +kernel

/-- The undieted tree is a solution for `d = 0`, as it loses no edge. -/
example : T.IsTreeDietSolution ⊤ 0 T.bag := by
  refine ⟨by decide +kernel, fun b' _ => ?_⟩
  have : (T.withBags T.bag).lostEdges ⊤ = ∅ := by decide +kernel
  simp [this]

/-- `b` is a solution for `d = 1`: every `1`-tree-diet of `T` loses an edge of the triangle. -/
example : T.IsTreeDietSolution ⊤ 1 b := by
  refine ⟨by decide +kernel, fun b' hb' => ?_⟩
  have hl : (T.withBags b).lostEdges ⊤ = {s(0, 2)} := by decide +kernel
  have key : ∀ b' : Fin 3 → Finset (Fin 3), T.IsDTreeDiet 1 b' →
      1 ≤ ((T.withBags b').lostEdges ⊤).card := by
    decide +kernel
  rw [hl, Finset.card_singleton]
  exact key b' hb'

/-- Emptying every bag is a `0`-tree-diet, but not a solution. -/
example : ¬T.IsTreeDietSolution ⊤ 0 fun _ => ∅ := by
  rintro ⟨-, h⟩
  have := h T.bag (by decide +kernel)
  revert this
  decide +kernel

/-- The bag-size form of a diet, applied to `b`. -/
example : T.IsTreeDiet b ∧ ∀ i, (b i).card ≤ 1 + 1 :=
  (T.isDTreeDiet_iff (tw := 2) (tw' := 1) (by decide +kernel) (by omega) b).1 (by decide +kernel)

/-! ### Colorings -/

example : T.RuleOne col 1 ∧ T.RuleTwo col 2 ∧ T.RuleThree col 2 ∧ T.RuleFour col 1 := by
  decide +kernel
example : T.IsValidColoring col := by decide +kernel
example : ¬T.RuleFour colR4 1 ∧ ¬T.IsValidColoring colR4 := by decide +kernel
example : ¬T.RuleOne colR1 1 ∧ ¬T.IsValidColoring colR1 := by decide +kernel
example : ¬T.RuleTwo colR2 2 ∧ T.RuleTwo col 2 := by decide +kernel
example : ¬T.RuleThree colR3 2 ∧ ¬T.IsValidColoring colR3 := by decide +kernel

example : T.IsValidBelow col 0 ∧ T.IsValidBelow colR1 2 ∧ ¬T.IsValidBelow colR4 0 := by
  decide +kernel

example : T.greenBag col 1 = {0, 1} ∧ T.greenBag col 2 = {1, 2} ∧ T.greenBag col 0 = ∅ := by
  decide +kernel
example : ∀ i, T.greenBag col i = b i := by decide +kernel
example : (T.greenTree col).bag 1 = {0, 1} ∧ (T.greenTree col).bag 2 = {1, 2} := by
  decide +kernel
example : T.realizableEdges ⊤ col = {s(0, 1), s(1, 2)} := by decide +kernel
example : T.realizableEdges ⊤ colR1 = {s(1, 2)} := by decide +kernel

example : T.IsDietValid 1 col := by decide +kernel
example : ¬T.IsDietValid 2 col ∧ ¬T.IsDietValid 1 colR4 := by decide +kernel

/-! ### Bag colorings, assignment maps and compatible colorings -/

/-- The orange vertex `2` of node `1` goes to its only child `2`. -/
def m : Fin 3 → Fin 3 := ![1, 1, 2]

example : (fun v : Fin 3 => if v = 0 then Color.green else .red) ∈ bagColorings {0} := by
  rw [bagColorings, Fintype.mem_piFinset]; decide +kernel
example : (fun _ : Fin 3 => Color.green) ∉ bagColorings {0} := by
  rw [bagColorings, Fintype.mem_piFinset]; decide +kernel
example : (bagColorings ({0, 1} : Finset (Fin 3))).card = 9 := by
  rw [card_bagColorings]; rfl

example : T.restrict col 2 0 = .red ∧ T.restrict col 2 1 = .green ∧
    T.restrict col 1 2 = .orange := by
  decide +kernel
example : T.restrict col 1 ∈ bagColorings (T.bag 1) ∧ col 1 ∉ bagColorings (T.bag 2) := by
  rw [bagColorings, bagColorings, Fintype.mem_piFinset, Fintype.mem_piFinset]; decide +kernel

example : greens (T.restrict col 1) = {0, 1} ∧ greens (T.restrict col 0) = ∅ := by
  decide +kernel

example : count ⊤ (T.restrict col 1) (T.restrict col 2) = {s(1, 2)} := by decide +kernel
example : count ⊤ (T.restrict col 1) (T.restrict col 1) = ∅ := by decide +kernel
example : count ⊤ (fun _ => .red) (T.restrict col 1) = {s(0, 1)} := by decide +kernel

example : m ∈ T.orangeMaps 1 (T.restrict col 1) := by
  rw [orangeMaps, Fintype.mem_piFinset]; decide +kernel
example : ![1, 1, 1] ∉ T.orangeMaps 1 (T.restrict col 1) := by
  rw [orangeMaps, Fintype.mem_piFinset]; decide +kernel
example : (T.orangeMaps 1 (T.restrict col 1)).card = 1 := by
  rw [orangeMaps, Fintype.card_piFinset]; decide +kernel

example : T.allowedColors 1 2 (T.restrict col 1) m 1 = {.green, .red} ∧
    T.allowedColors 1 2 (T.restrict col 1) m 2 = {.orange, .green} ∧
    T.allowedColors 1 2 (T.restrict col 1) m 0 = {.red} ∧
    T.allowedColors 1 2 (T.restrict col 1) ![1, 1, 1] 2 = {.red} ∧
    T.allowedColors 0 1 (fun _ => .red) m 0 = {.orange, .green} := by
  decide +kernel

example : T.restrict col 2 ∈ T.compatible 1 2 (T.restrict col 1) m := by
  rw [compatible, Fintype.mem_piFinset]; decide +kernel
example : T.restrict colR4 2 ∉ T.compatible 1 2 (T.restrict col 1) m := by
  rw [compatible, Fintype.mem_piFinset]; decide +kernel
example : (T.compatible 1 2 (T.restrict col 1) m).card = 4 := by
  rw [compatible, Fintype.card_piFinset]; decide +kernel

/-! ### The recurrence, the table and the dynamic program -/

/-- With a zero table, the recurrence at node `1` with `col`'s coloring counts the best child
coloring's new edges: `s(1, 2)` and `s(0, 2)` are not both visible, so one edge. -/
example : T.recurrence ⊤ (fun _ _ => 0) 1 (T.restrict col 1) = 1 := by
  unfold recurrence; decide +kernel
/-- At the leaf `2` the recurrence is the empty sum. -/
example : T.recurrence ⊤ (fun _ _ => ⊥) 2 (T.restrict col 2) = 0 := by
  unfold recurrence; decide +kernel
/-- A table of `⊥` at the child makes the recurrence at node `1` equal to `⊥`. -/
example : T.recurrence ⊤ (fun _ _ => ⊥) 1 (T.restrict col 1) = ⊥ := by
  unfold recurrence; decide +kernel

example : T.belowEdges ⊤ col 0 = {s(0, 1), s(1, 2)} ∧ T.belowEdges ⊤ col 1 = {s(1, 2)} ∧
    T.belowEdges ⊤ col 2 = ∅ := by
  decide +kernel

private theorem subtree_two : T.subtree 2 = {2} := by decide +kernel

private theorem belowEdges_two (c : Fin 3 → Fin 3 → Color) : T.belowEdges ⊤ c 2 = ∅ := by
  refine Finset.filter_false_of_mem fun e _ => ?_
  rintro ⟨⟨j, hj, hj2, -⟩, -⟩
  rw [subtree_two, Finset.mem_singleton] at hj
  exact hj2 hj

private theorem col_mem_cellColorings : col ∈ T.cellColorings 1 2 (T.restrict col 2) :=
  T.mem_cellColorings.2 ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The leaf cell with `col`'s coloring and target `1` is `0`. -/
example : T.cell ⊤ 1 2 (T.restrict col 2) = 0 := by
  unfold cell
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.le_sup_of_le col_mem_cellColorings ?_)
  · rw [belowEdges_two]; rfl
  · rw [belowEdges_two]; rfl

/-- With target `0`, the leaf cell with two green vertices is `⊥`. -/
example : T.cell ⊤ 0 2 (T.restrict col 2) = ⊥ := by
  have : T.cellColorings 0 2 (T.restrict col 2) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
    obtain ⟨hc, -, hg⟩ := T.mem_cellColorings.1 hc
    have h2 := hg 2 (by decide +kernel)
    have hsub : ({1, 2} : Finset (Fin 3)) ⊆ T.greenBag c 2 := by
      intro v hv
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_filter.2 ⟨by decide +kernel,
          (hc 1 (by decide +kernel)).trans (by decide +kernel)⟩
      · exact Finset.mem_filter.2 ⟨by decide +kernel,
          (hc 2 (by decide +kernel)).trans (by decide +kernel)⟩
    have := (Finset.card_le_card hsub).trans h2
    exact absurd this (by decide)
  unfold cell
  rw [this, Finset.sup_empty]

/-- The edge `⊤` on `Fin 2` with the path `0 → 1` and bags `∅`, `{0, 1}`. -/
abbrev P : RootedBagTree (Fin 2) where
  n := 1
  parent := ![0, 0]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![∅, {0, 1}]

/-- With target width `1` the dynamic program keeps the edge. -/
example : P.dp ⊤ 1 0 (fun _ => .red) = 1 := by decide +kernel

/-- With target width `0` the dynamic program loses the edge. -/
example : P.dp ⊤ 0 0 (fun _ => .red) = 0 := by decide +kernel

/-- On the triangle, target width `1` keeps two of the three edges. -/
example : T.dp ⊤ 1 0 (fun _ => .red) = 2 := by decide +kernel

/-- On the triangle, target width `2` keeps all three edges. -/
example : T.dp ⊤ 2 0 (fun _ => .red) = 3 := by decide +kernel

/-- A coloring with three green vertices exceeds the target `1`. -/
example : T.dp ⊤ 1 1 (fun _ => .green) = ⊥ := by
  rw [dp_eq]; exact ite_eq_right_iff.2 fun h => absurd h (by decide +kernel)

/-! ### Counting -/

example : T.dpCells = 37 := by decide +kernel
example : T.dpCells ≠ 36 := by decide +kernel
example : T.dpCells ≤ 3 ^ (2 + 1) * (T.n + 1) :=
  T.dpCells_le fun i => by revert i; decide +kernel

example : P.dpWork = 4 := by decide +kernel
example : P.dpWork ≠ 3 := by decide +kernel
example : T.dpWork ≤ 6 * 1 ^ (2 + 2) * 6 ^ 2 * (T.n + 1) :=
  T.dpWork_le (fun i => by revert i; decide +kernel) le_rfl fun i => by revert i; decide +kernel
example : T.dpWork ≤ 24 * 12 ^ 2 * (T.n + 1) :=
  T.dpWork_le_of_binary (fun i => by revert i; decide +kernel) fun i => by
    revert i; decide +kernel

example : (T.compatible 1 2 (T.restrict col 1) m).card ≤ 2 ^ (T.bag 2).card :=
  T.card_compatible_le 1 2 _ m
example : (T.orangeMaps 1 (T.restrict col 1)).card ≤ 1 ^ (T.bag 1).card :=
  T.card_orangeMaps_le le_rfl (fun i => by revert i; decide +kernel) 1 _

example : (T.visibleEdges ⊤).card + (T.lostEdges ⊤).card = 3 := by
  rw [card_visibleEdges_add_card_lostEdges]; decide +kernel

end DomainsTest.Biology.ComputationalBiology.TreeDiet
