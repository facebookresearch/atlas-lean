/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

-- The private witness is tested as well.
import all MathlibExt.GraphTheory.FlowPolynomialRealRoots
import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank
import Mathlib.Tactic

/-! # Flow polynomials of small multigraphs -/

open Finset SimpleGraph StatMech.Lattice
open MathlibExt.GraphTheory.FlowPolynomialRealRootsOpenGardenProblem135Wanted

-- Without edges the flow polynomial is one, however many isolated vertices there are.
example (n : ℕ) (x : ℝ) : flowPolynomial (Fin.elim0 : Fin 0 → Sym2 (Fin n)) x = 1 := by
  have h (A : Finset (Fin 0)) : spanning (Fin.elim0 : Fin 0 → Sym2 (Fin n)) A = ⊥ := by
    ext
    simp [spanning]
  rw [flowPolynomial, univ_unique, sum_singleton, h, card_components_bot]
  simp [eq_empty_of_isEmpty]

-- A loop is an edge of the graph: it contributes the factor `x - 1`.
example (x : ℝ) : flowPolynomial (fun _ : Fin 1 => s((0 : Fin 1), 0)) x = x - 1 := by
  have h (G : SimpleGraph (Fin 1)) : Nat.card G.ConnectedComponent = 1 :=
    card_connectedComponent_eq_one_iff.2 .of_subsingleton
  rw [flowPolynomial, show (univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide,
    sum_pair (by decide), h, h]
  norm_num
  ring

/-- Two vertices joined by `n` parallel edges. -/
private lemma flowPolynomial_parallel (n : ℕ) (x : ℝ) :
    flowPolynomial (fun _ : Fin n => s((0 : Fin 2), 1)) x = ∑ m ∈ range (n + 1),
      n.choose m • ((-1) ^ (n - m) * x ^ (m + (if m = 0 then 2 else 1) - 2)) := by
  have h (A : Finset (Fin n)) : Nat.card (spanning (fun _ : Fin n => s((0 : Fin 2), 1))
      A).ConnectedComponent = if #A = 0 then 2 else 1 := by
    split_ifs with hA
    · have : spanning (fun _ : Fin n => s((0 : Fin 2), 1)) A = ⊥ := by
        ext
        simp [spanning, card_eq_zero.1 hA]
      rw [this, card_components_bot, Nat.card_fin]
    · obtain ⟨e, he⟩ := card_ne_zero.1 hA
      refine card_connectedComponent_eq_one_iff.2 (connected_iff_exists_forall_reachable _ |>.2
        ⟨0, fun v => ?_⟩)
      obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
      · rfl
      · exact Adj.reachable ⟨by decide, .inl ⟨e, he, rfl⟩⟩
  simp only [flowPolynomial, h, Fintype.card_fin]
  rw [← powerset_univ, sum_powerset_apply_card
    (fun m => (-1 : ℝ) ^ (n - m) * x ^ (m + (if m = 0 then 2 else 1) - 2)), card_univ,
    Fintype.card_fin]

-- The flow polynomial of a bridge vanishes identically, so the conjecture excludes it.
example (x : ℝ) : flowPolynomial (fun _ : Fin 1 => s((0 : Fin 2), 1)) x = 0 := by
  simp [flowPolynomial_parallel, sum_range_succ]

-- Parallel edges are different edges.
example (x : ℝ) : flowPolynomial (fun _ : Fin 3 => s((0 : Fin 2), 1)) x = (x - 1) * (x - 2) := by
  simp [flowPolynomial_parallel, sum_range_succ]
  ring

-- The witness is cubic and has neither loops nor parallel edges.
example : ∀ v, #{e | (graph e).1 = v} + #{e | (graph e).2 = v} = 3 := by decide +kernel
example : ∀ e, ¬ (pairEnds graph e).IsDiag := by decide +kernel
example : (pairEnds graph).Injective := by decide +kernel

-- The conjecture fails at a root above four of a flow polynomial that is not identically zero.
example : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (ends : E → Sym2 V),
    (∃ x, flowPolynomial ends x ≠ 0) ∧ ∃ x, flowPolynomial ends x = 0 ∧ 4 < x := by
  simpa [flowRootsAtMostFour, not_forall] using flowRootsAtMostFour_refuted
