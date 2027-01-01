/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.GraphMSO
import Mathlib.Data.Fin.VecNotation

/-! # Tests for monadic second-order logic over labelled graphs

On the graph `path`, with the nodes `0, 1, 2` labelled by themselves, an edge `0 → 1` labelled
`true` and an edge `1 → 2` labelled `false`:

* some edge has the label `true` (an existential formula over nodes);
* every edge labelled `false` ends in the node labelled `2` (a universal formula with an
  implication);
* no edge labelled `true` leaves the node `1` (a negated existential at a free node variable);
* the node `2` is reachable from the node `0` (a formula with a set quantifier);
* `path` is isomorphic to itself.

In the graph without nodes, the formula `∀x ⊥` holds. -/

namespace Cslib.Logic.GraphMSO.Tests

open Formula

/-- The path `0 → 1 → 2` with edge labels `true`, `false`. -/
private def path : LabelledGraph (Fin 3) (Fin 3) Bool where
  edge u b v := (v : ℕ) = u + 1 ∧ b = decide ((u : ℕ) = 0)
  label u := u

-- Some edge has the label `true`: `∃x ∃y edge_true(x, y)`.
example : (ex (ex (edge true 1 0)) : Formula (Fin 3) Bool 0 0).Realize path Fin.elim0
    Fin.elim0 := by
  simp only [realize_ex, realize_edge, Fin.cons_zero, Fin.cons_one]
  exact ⟨0, 1, rfl, rfl⟩

-- Every edge labelled `false` ends in the node labelled `2`: `∀x ∀y (edge_false(x, y) → lab_2(y))`.
example : (all (all ((edge false 1 0).imp (lab 2 0))) : Formula (Fin 3) Bool 0 0).Realize path
    Fin.elim0 Fin.elim0 := by
  simp only [realize_all, realize_imp, realize_edge, realize_lab, Fin.cons_zero, Fin.cons_one]
  intro u v ⟨huv, hb⟩
  have hu : (u : ℕ) ≠ 0 := by simpa [eq_comm] using hb
  exact Fin.ext (by simp [path] at huv ⊢; omega)

-- No edge labelled `true` leaves the node `1`: `¬ ∃y edge_true(x, y)` at `x = 1`.
example : ((ex (edge true 1 0)).neg : Formula (Fin 3) Bool 1 0).Realize path ![1] Fin.elim0 := by
  simp only [realize_neg, realize_ex, realize_edge, Fin.cons_zero, Fin.cons_one, not_exists]
  rintro v ⟨-, h⟩
  exact absurd h (by decide)

/-- Reachability from the node variable `0` to the node variable `1`: every set of nodes that
contains the first and is closed under the edges of both labels contains the second,
`∀X ((x ∈ X ∧ closed(X)) → y ∈ X)`. -/
private def reach : Formula (Fin 3) Bool 2 0 :=
  allSet (((mem 0 0).and (all (all (((mem 1 0).and ((edge true 1 0).or (edge false 1 0))).imp
    (mem 0 0))))).imp (mem 1 0))

-- The node `2` is reachable from the node `0` along the path.
example : reach.Realize path ![0, 2] Fin.elim0 := by
  simp only [reach, realize_allSet, realize_imp, realize_and, realize_or, realize_all,
    realize_mem, realize_edge, Fin.cons_zero, Fin.cons_one]
  intro U ⟨h0, hc⟩
  have h1 : (1 : Fin 3) ∈ U := hc 0 1 ⟨by simpa using h0, Or.inl ⟨rfl, rfl⟩⟩
  simpa using hc 1 2 ⟨h1, Or.inr ⟨rfl, rfl⟩⟩

/-- The graph with no node. -/
private def empty : LabelledGraph (Fin 0) Unit Unit where
  edge _ _ _ := False
  label _ := ()

-- In the graph without nodes the formula `∀x ⊥` holds.
example : (all bot : Formula Unit Unit 0 0).Realize empty Fin.elim0 Fin.elim0 := by
  simp only [realize_all]
  exact fun v => v.elim0

-- Isomorphism is reflexive and symmetric.
example : path.Iso path := (LabelledGraph.Iso.refl path).symm

end Cslib.Logic.GraphMSO.Tests
