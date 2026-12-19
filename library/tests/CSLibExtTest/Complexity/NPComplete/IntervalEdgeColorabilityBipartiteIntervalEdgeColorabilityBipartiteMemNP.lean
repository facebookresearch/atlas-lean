/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartiteIntervalEdgeColorabilityBipartiteMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for interval edge-colorability NP certificates

These corollaries exercise completeness and soundness of the NP characterization.
-/

open MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    ∀ x, intervalEdgeColorabilityBipartiteDec x →
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) := by
  obtain ⟨p, R, hR, h⟩ := intervalEdgeColorabilityBipartite_mem_NP
  exact ⟨p, R, hR, fun x hx => (h x).mp hx⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    ∀ x w, w.length ≤ p.eval x.length → R (x, w) →
      intervalEdgeColorabilityBipartiteDec x := by
  obtain ⟨p, R, hR, h⟩ := intervalEdgeColorabilityBipartite_mem_NP
  exact ⟨p, R, hR, fun x w hw hRw => (h x).mpr ⟨w, hw, hRw⟩⟩

example : intervalEdgeColorabilityBipartiteDec [] = false := by
  classical
  rfl

example : ¬ WellFormed (2, [(0, 1), (1, 0)]) := by
  intro h
  have he := h.1.2 (0, 1) (by simp)
  simp at he

private theorem oneEdge_yes : WellFormed (3, [(0, 1)]) ∧
    IntervalEdgeColorabilityBipartiteFeasible (3, [(0, 1)]) := by
  classical
  let i : IntervalEdgeColorabilityBipartiteInstance := (3, [(0, 1)])
  have heq : ∀ e : (Graph i).edgeSet, (e : Sym2 (Fin 3)) = s(0, 1) := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      change s(u, v) = s(0, 1)
      change u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1)] ∨ (v.val, u.val) ∈ [(0, 1)]) at he
      simp only [List.mem_singleton, Prod.mk.injEq] at he
      rcases he.2 with h | h
      · have hu : u = 0 := Fin.ext h.1
        have hv : v = 1 := Fin.ext h.2
        rw [hu, hv]
      · have hv : v = 0 := Fin.ext h.1
        have hu : u = 1 := Fin.ext h.2
        rw [hu, hv, Sym2.eq_swap]
  let e : (Graph i).edgeSet := ⟨s(0, 1), by
    change (0 : Fin 3) ≠ 1 ∧ (_ ∈ [(0, 1)] ∨ _ ∈ [(0, 1)])
    decide⟩
  let c : (Graph i).lineGraph.Coloring (Fin 1) :=
    SimpleGraph.Coloring.mk (fun _ => 0) (fun {a b} h =>
      False.elim (h.1 (Subtype.ext ((heq a).trans (heq b).symm))))
  refine ⟨⟨by decide, ?_⟩, 1, by decide, c, ?_, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 3 => if v = 0 then 0 else (1 : Fin 2)) ?_⟩
    intro u v h
    fin_cases u <;> fin_cases v <;>
      simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel]
  · intro k
    exact ⟨e, Subsingleton.elim _ _⟩
  · intro v
    refine ⟨fun _ ha _ _ _ _ => ?_⟩
    obtain ⟨a, hva, _⟩ := ha
    exact ⟨a, hva, Subsingleton.elim _ _⟩

example : intervalEdgeColorabilityBipartiteDec
    (MetaMathlibExt.BitstringEncoding.bitEncode
      ((3, [(0, 1)]) : IntervalEdgeColorabilityBipartiteInstance)) = true := by
  classical
  simpa [intervalEdgeColorabilityBipartiteDec] using oneEdge_yes
