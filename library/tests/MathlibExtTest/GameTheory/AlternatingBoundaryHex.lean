/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AlternatingBoundaryHex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # A six-arc disk with one subdivided rim arc

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.4, Example 1.2.10 and Theorem 1.2.11, p. 26,
discuss six-sided Hex and boards with multiple boundary segments. The seven-vertex rim,
central cone and incidence and path checks are an independent example here. -/

open MathlibExt.GameTheory.AlternatingBoundaryHex

private def lengths (b : Bool) (i : Fin 3) : ℕ := if b = true ∧ i = 0 then 1 else 0
private abbrev V := Site Unit lengths

-- The first blue arc has two sites, all five other arcs have one. Put a single cell at the
-- center and cone each of the seven successive boundary edges to it.
private def around : Fin 7 → V :=
  ![rim true 0 0, rim true 0 1, rim false 0 0, rim true 1 0, rim false 1 0,
    rim true 2 0, rim false 2 0]

private def triple (k : Fin 7) : Fin 3 → V := ![Sum.inl (), around k, around (k + 1)]
private def fan (k : Fin 7) : Fin 3 ↪ V where
  toFun := triple k
  inj' := by
    have h : ∀ j, Function.Injective (triple j) := by
      unfold Function.Injective
      decide
    exact h k

private instance (e : Finset V) : Decidable (RimEdge e) := by unfold RimEdge; infer_instance

-- Verify the actual face incidence counts, not a path or a boundary-pairing hypothesis.
set_option maxRecDepth 4096 in
private theorem fan_incidence : HasRimIncidence fan := by
  unfold HasRimIncidence
  dsimp only
  decide

private theorem fan_local : ∀ b i j u v, (boardGraph fan).Adj (rim b i u) (rim b j v) → i = j := by
  change ∀ b i j u v, (∃ t k l, k ≠ l ∧ fan t k = rim b i u ∧ fan t l = rim b j v) → i = j
  decide

-- Whichever color is given to the central cell, distinct arcs of that color are connected
-- through the cell by a simple path. No other boundary sites occur along that path.
example (d : Bool) : ∃ i j : Fin 3, i ≠ j ∧ ∃ (u : Fin (lengths d i + 1)) (v : Fin (lengths d j + 1))
    (p : (boardGraph fan).Path (rim d i u) (rim d j v)), Sum.inl () ∈ p.val.support ∧
    ∀ x ∈ p.val.support, paint (fun _ : Unit => d) x = d ∧ (x.isLeft ∨ x = rim d i u ∨ x = rim d j v) := by
  obtain ⟨b, i, j, hij, u, v, p, ⟨z, hz⟩, hp⟩ :=
    crossing_through_cells fan fan_incidence (fun _ => d) fan_local
  obtain rfl : d = b := (hp _ hz).1
  exact ⟨i, j, hij, u, v, p, hz, hp⟩
