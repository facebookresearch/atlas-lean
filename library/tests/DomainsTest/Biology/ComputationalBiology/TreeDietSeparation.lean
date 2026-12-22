/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TreeDietSeparation
public import Mathlib.Data.Fin.VecNotation

/-! Tests for the separation lemma of the tree-diet coloring.

The trees have vertex type `Fin 2` and the graph is the single edge `⊤`, `e = s(0, 1)`.

* `P` is the path `0 → 1 → 2 → 3` with bags `∅, {0, 1}, {0, 1}, {0, 1}` and `colP` colors both
  vertices green below the root: `e` is green at `1`, `2` and `3`, and only the node `1` counts it.
* `B` has root `0` with child `1`, whose children are `2` and `3`, all four bags but the root's
  being `{0, 1}`. Under `colB` vertex `0` is orange at `1`, green at `2` and red at `3`, and vertex
  `1` is green at `1`, `2` and `3`: `e` is green only at `2`, which counts it.
* `colBad` makes both vertices orange at `1` and green at `2` and `3`, breaking (R4): then `e` is
  counted at `2` and at `3`, and the green tree has disconnected occurrences.
* `R` is the path `0 → 1` with both bags `{0, 1}` and everything green: without an empty root bag
  no node `j ≠ 0` counts `e`.
* `S` is the star with root `0`, empty root bag and leaves `1`, `2` with bags `{0, 1}`, everything
  green: its occurrences are not connected, and `e` is counted at both leaves.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.TreeDietSeparation

open Domains.Biology.ComputationalBiology.TreeDiet RootedBagTree

/-- The path `0 → 1 → 2 → 3` with bags `∅, {0, 1}, {0, 1}, {0, 1}`. -/
abbrev P : RootedBagTree (Fin 2) where
  n := 3
  parent := ![0, 0, 1, 2]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![∅, {0, 1}, {0, 1}, {0, 1}]

/-- Both vertices green at every node but the root. -/
def colP : Fin 4 → Fin 2 → Color := ![fun _ => .red, fun _ => .green, fun _ => .green,
  fun _ => .green]

/-- The root `0` with child `1`, whose children are `2` and `3`. -/
abbrev B : RootedBagTree (Fin 2) where
  n := 3
  parent := ![0, 0, 1, 1]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![∅, {0, 1}, {0, 1}, {0, 1}]

/-- Vertex `0` orange at `1`, green at `2`, red at `3`; vertex `1` green below the root. -/
def colB : Fin 4 → Fin 2 → Color :=
  ![fun _ => .red, ![.orange, .green], ![.green, .green], ![.red, .green]]

/-- Both vertices orange at `1` and green at `2` and `3`, breaking (R4) at `1`. -/
def colBad : Fin 4 → Fin 2 → Color :=
  ![fun _ => .red, fun _ => .orange, fun _ => .green, fun _ => .green]

/-- The path `0 → 1` with both bags `{0, 1}`. -/
abbrev R : RootedBagTree (Fin 2) where
  n := 1
  parent := ![0, 0]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![{0, 1}, {0, 1}]

/-- The star with root `0` and leaves `1`, `2`, with bags `∅, {0, 1}, {0, 1}`. -/
abbrev S : RootedBagTree (Fin 2) where
  n := 2
  parent := ![0, 0, 0]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![∅, {0, 1}, {0, 1}]

/-! ### The path `P` -/

example : P.IsConnectedOccurrences ∧ P.bag 0 = ∅ ∧ P.IsValidColoring colP := by decide +kernel
example : P.realizableEdges ⊤ colP = {s(0, 1)} := by decide +kernel

/-- Only the node `1` counts `s(0, 1)`: at `2` and `3` both ends are green in the parent too. -/
example : ∀ j : Fin 4,
    (j ≠ 0 ∧ s(0, 1) ∈ count ⊤ (P.restrict colP (P.parent j)) (P.restrict colP j)) ↔ j = 1 := by
  decide +kernel

/-- The node the separation lemma gives is `1`, and the nodes where both ends of `s(0, 1)` are
green lie in its subtree. -/
example : ∀ k : Fin 4, s(0, 1) ∈ (P.greenBag colP k).sym2 → k ∈ P.subtree 1 := by
  obtain ⟨j, ⟨hj0, hj⟩, -, hsub⟩ := P.existsUnique_mem_count (by decide +kernel)
    (by decide +kernel) ⊤ colP (by decide +kernel) s(0, 1) (by decide +kernel)
  have key : ∀ j : Fin 4, j ≠ 0 →
      s(0, 1) ∈ count ⊤ (P.restrict colP (P.parent j)) (P.restrict colP j) → j = 1 := by
    decide +kernel
  exact key j hj0 hj ▸ hsub

example : (P.greenTree colP).IsConnectedOccurrences :=
  IsValidColoring.isConnectedOccurrences_greenTree (by decide +kernel) (by decide +kernel)

/-! ### The branching tree `B` -/

example : B.IsConnectedOccurrences ∧ B.bag 0 = ∅ ∧ B.IsValidColoring colB := by decide +kernel
example : B.greenBag colB 1 = {1} ∧ B.greenBag colB 2 = {0, 1} ∧ B.greenBag colB 3 = {1} := by
  decide +kernel

/-- Only the node `2`, where vertex `0` turns green below its orange occurrence, counts
`s(0, 1)`. -/
example : ∀ j : Fin 4,
    (j ≠ 0 ∧ s(0, 1) ∈ count ⊤ (B.restrict colB (B.parent j)) (B.restrict colB j)) ↔ j = 2 := by
  decide +kernel

example : (B.greenTree colB).IsConnectedOccurrences :=
  IsValidColoring.isConnectedOccurrences_greenTree (by decide +kernel) (by decide +kernel)

/-- Without (R4) at the node `1`, `s(0, 1)` is counted at both children of `1`. -/
example : ¬B.IsValidColoring colBad ∧ ¬B.RuleFour colBad 1 ∧
    s(0, 1) ∈ count ⊤ (B.restrict colBad 1) (B.restrict colBad 2) ∧
    s(0, 1) ∈ count ⊤ (B.restrict colBad 1) (B.restrict colBad 3) := by
  decide +kernel

example : ¬(B.greenTree colBad).IsConnectedOccurrences := by decide +kernel

/-! ### The empty root bag and the connected occurrences are needed -/

/-- With a nonempty root bag, the realizable edge `s(0, 1)` is counted at no node `j ≠ 0`. -/
example : R.IsConnectedOccurrences ∧ R.IsValidColoring (fun _ _ => .green) ∧
    s(0, 1) ∈ R.realizableEdges ⊤ (fun _ _ => .green) ∧
    ¬∃ j : Fin 2, j ≠ 0 ∧
      s(0, 1) ∈ count ⊤ (R.restrict (fun _ _ => .green) (R.parent j))
        (R.restrict (fun _ _ => .green) j) := by
  decide +kernel

/-- With disconnected occurrences, `s(0, 1)` is counted at both leaves. -/
example : ¬S.IsConnectedOccurrences ∧ S.IsValidColoring (fun _ _ => .green) ∧
    s(0, 1) ∈ count ⊤ (S.restrict (fun _ _ => .green) 0) (S.restrict (fun _ _ => .green) 1) ∧
    s(0, 1) ∈ count ⊤ (S.restrict (fun _ _ => .green) 0) (S.restrict (fun _ _ => .green) 2) := by
  decide +kernel

end DomainsTest.Biology.ComputationalBiology.TreeDietSeparation
