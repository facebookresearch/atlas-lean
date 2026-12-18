/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TreeDietColorings
public import Mathlib.Data.Fin.VecNotation

/-! Tests for the equivalence of tree-diets and valid colorings.

* `B` has root `0` with child `1`, whose children are `2` and `3`, on the vertex type `Fin 2`, with
  every bag `{0, 1}`, and the graph is the single edge `⊤`, `s(0, 1)`. The `1`-tree-diet `bB`
  keeps vertex `0` only at `2` and vertex `1` everywhere else; the coloring `colB` built from it
  makes vertex `0` orange at `0` and `1`, green at `2` and red at `3`, and vertex `1` red at `2`.
  Both lose `s(0, 1)`. No `1`-tree-diet of `B` keeps `s(0, 1)`, so by Proposition 1 no
  `1`-diet-valid coloring does either.
* `R` is the path `0 → 1` with both bags `{0, 1}`, and the `1`-tree-diet `bR` drops vertex `0`
  from both bags. Coloring vertex `0` red at both nodes breaks (R1) at the root: every valid
  coloring with green part `bR` makes vertex `0` orange at both nodes, and one exists.
* `D` is the path `0 → 1 → 2` on `Fin 3` with bags `{0, 1}, {1, 2}, {0, 2}`, whose occurrences of
  vertex `0` are not connected, and `H` has the edges `s(0, 1)` and `s(0, 2)`: coloring everything
  green is `0`-diet-valid and loses no edge of `H`, but every `0`-tree-diet loses one, so
  Proposition 1 fails without connected occurrences.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.TreeDietColorings

open Domains.Biology.ComputationalBiology.TreeDiet RootedBagTree

/-- The root `0` with child `1`, whose children are `2` and `3`, all bags `{0, 1}`. -/
abbrev B : RootedBagTree (Fin 2) where
  n := 3
  parent := ![0, 0, 1, 1]
  parent_zero := rfl
  parent_lt := by decide
  bag := fun _ => {0, 1}

/-- Vertex `0` kept only at `2`, vertex `1` kept at `0`, `1` and `3`. -/
def bB : Fin 4 → Finset (Fin 2) := ![{1}, {1}, {0}, {1}]

/-- Vertex `0` orange at `0` and `1`, green at `2`, red at `3`; vertex `1` red at `2` only. -/
def colB : Fin 4 → Fin 2 → Color :=
  ![![.orange, .green], ![.orange, .green], ![.green, .red], ![.red, .green]]

/-- The path `0 → 1` with both bags `{0, 1}`. -/
abbrev R : RootedBagTree (Fin 2) where
  n := 1
  parent := ![0, 0]
  parent_zero := rfl
  parent_lt := by decide
  bag := fun _ => {0, 1}

/-- Vertex `0` dropped from both bags. -/
def bR : Fin 2 → Finset (Fin 2) := fun _ => {1}

/-- The path `0 → 1 → 2` with bags `{0, 1}, {1, 2}, {0, 2}`. -/
abbrev D : RootedBagTree (Fin 3) where
  n := 2
  parent := ![0, 0, 1]
  parent_zero := rfl
  parent_lt := by decide
  bag := ![{0, 1}, {1, 2}, {0, 2}]

/-- The graph with the edges `s(0, 1)` and `s(0, 2)`. -/
abbrev H : SimpleGraph (Fin 3) where
  Adj a b := a ≠ b ∧ (a = 0 ∨ b = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b ∧ (a = 0 ∨ b = 0)))

/-! ### The branching tree `B` -/

example : B.IsConnectedOccurrences := by decide +kernel

/-- `bB` is a `1`-tree-diet losing `s(0, 1)`, and `colB` is a `1`-diet-valid coloring with green
part `bB`, so it loses `s(0, 1)` too. -/
example : B.IsDTreeDiet 1 bB ∧ (B.withBags bB).lostEdges ⊤ = {s(0, 1)} ∧
    B.IsDietValid 1 colB ∧ B.greenBag colB = bB ∧ (B.greenTree colB).lostEdges ⊤ = {s(0, 1)} := by
  decide +kernel

/-- From the tree-diet `bB`, Proposition 1 gives a `1`-diet-valid coloring losing `s(0, 1)`. -/
example : ∃ col, B.IsDietValid 1 col ∧ (B.greenTree col).lostEdges ⊤ = {s(0, 1)} :=
  (exists_isDTreeDiet_iff_exists_isDietValid B (by decide +kernel) ⊤ 1 _).1
    ⟨bB, by decide +kernel, by decide +kernel⟩

/-- From the coloring `colB`, Proposition 1 gives a `1`-tree-diet losing `s(0, 1)`. -/
example : ∃ b, B.IsDTreeDiet 1 b ∧ (B.withBags b).lostEdges ⊤ = {s(0, 1)} :=
  (exists_isDTreeDiet_iff_exists_isDietValid B (by decide +kernel) ⊤ 1 _).2
    ⟨colB, by decide +kernel, by decide +kernel⟩

/-- No `1`-tree-diet of `B` keeps `s(0, 1)`, so no `1`-diet-valid coloring keeps it. -/
example : ¬∃ col, B.IsDietValid 1 col ∧ (B.greenTree col).lostEdges ⊤ = ∅ := by
  rw [← exists_isDTreeDiet_iff_exists_isDietValid B (by decide +kernel)]
  decide +kernel

/-- The green part of the valid coloring `colB` is a tree-diet. -/
example : B.IsTreeDiet (B.greenBag colB) :=
  IsValidColoring.isTreeDiet_greenBag (by decide +kernel) (by decide +kernel)

/-! ### A vertex dropped from every bag -/

example : R.IsConnectedOccurrences ∧ R.IsDTreeDiet 1 bR := by decide +kernel

/-- Coloring the dropped vertex red at both nodes breaks (R1) at the root. -/
example : ¬R.RuleOne ![![.red, .green], ![.red, .green]] 0 := by decide +kernel

/-- Every valid coloring with green part `bR` makes vertex `0` orange at both nodes. -/
example : ∀ col, R.IsValidColoring col → R.greenBag col = bR →
    col 0 0 = .orange ∧ col 1 0 = .orange := by
  decide +kernel

/-- A valid coloring with green part `bR` exists; vertex `0` is orange at both nodes in it. -/
example : ∃ col, R.IsValidColoring col ∧ R.greenBag col = bR ∧ col 0 0 = .orange ∧
    col 1 0 = .orange := by
  have horange : ∀ col, R.IsValidColoring col → R.greenBag col = bR →
      col 0 0 = .orange ∧ col 1 0 = .orange := by
    decide +kernel
  obtain ⟨col, hcol, hg⟩ :=
    IsTreeDiet.exists_isValidColoring_greenBag_eq (T := R) (by decide +kernel) (b := bR)
      (by decide +kernel)
  exact ⟨col, hcol, hg, horange col hcol hg⟩

/-! ### Connected occurrences are needed -/

/-- Coloring everything green is `0`-diet-valid and loses no edge of `H`, but every `0`-tree-diet
loses an edge of `H`. -/
example : ¬D.IsConnectedOccurrences ∧
    (D.IsDietValid 0 (fun _ _ => .green) ∧ (D.greenTree fun _ _ => .green).lostEdges H = ∅) ∧
    ¬∃ b, D.IsDTreeDiet 0 b ∧ (D.withBags b).lostEdges H = ∅ := by
  decide +kernel

/-- The green part of that valid coloring is no tree-diet. -/
example : D.IsValidColoring (fun _ _ => .green) ∧ ¬D.IsTreeDiet (D.greenBag fun _ _ => .green) := by
  decide +kernel

end DomainsTest.Biology.ComputationalBiology.TreeDietColorings
