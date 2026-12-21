/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ComplexBalancedGLV
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Tests for complex-balanced generalized Lotka–Volterra systems: the complete graph on the unit
vectors of `ℝ³` is weakly reversible and complex balanced at `(1, 1, 1)` for unit weights, so by
`globalStability` the state `(2, 2, 2)` is a steady state; a single edge has deficiency zero and
is not weakly reversible, so by `deficiencyZero` its system has no positive steady state. -/

open Domains.Biology.Dynamics.ComplexBalancedGLV MathlibExt.Biology.Dynamics

namespace DomainsTest.Biology.Dynamics.ComplexBalancedGLV

/-- The E-graph in `ℝ³` whose vertices are the unit vectors, with every edge `(i, j)`, `i ≠ j`. -/
noncomputable def triangle : EGraph 3 (Fin 3) where
  vertex i := Pi.single i 1
  vertex_injective i j h := by
    have := congrFun h i
    by_contra hij
    simp [Ne.symm hij] at this
  edges := Finset.univ.filter fun e => e.1 ≠ e.2
  fst_ne_snd e he := (Finset.mem_filter.1 he).2

/-- Every edge of `triangle` is reversed by another edge. -/
example : triangle.network.IsWeaklyReversible := by
  intro r
  have hne := (Finset.mem_filter.1 r.2).2
  exact Relation.ReflTransGen.single
    ⟨⟨(r.1.2, r.1.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm hne⟩⟩, rfl, rfl⟩

/-- With unit weights, `(1, 1, 1)` is complex balanced: two edges leave and two enter each
vertex. -/
theorem triangle_isComplexBalanced :
    triangle.IsComplexBalanced (fun _ => 1) (fun _ => 1) := by
  intro v
  simp only [Real.one_rpow, Finset.prod_const_one, mul_one, Finset.sum_const, nsmul_eq_mul]
  congr 1
  revert v
  decide

/-- By `globalStability`, `(2, 2, 2)` is a steady state: `log 2 · (1, 1, 1)` is orthogonal to the
edge vectors `eⱼ - eᵢ`. -/
example : triangle.glvField (fun _ => 1) 1 (fun _ => 2) = 0 := by
  have h1 := (globalStability (G := triangle) (κ := fun _ => 1) (fun _ _ => one_pos)
    (xstar := fun _ => 1) (fun _ => one_pos) triangle_isComplexBalanced).1
  rw [h1 (fun _ => 2) fun _ => two_pos]
  intro v hv
  simp only [Real.log_one, sub_zero]
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, rfl⟩ := hv
    change (fun _ => Real.log 2) ⬝ᵥ (Pi.single r.1.2 1 - Pi.single r.1.1 1) = 0
    rw [dotProduct_sub, dotProduct_single, dotProduct_single, sub_self]
  | zero => exact dotProduct_zero _
  | add u w _ _ hu hw => rw [dotProduct_add, hu, hw, add_zero]
  | smul c u _ hu => rw [dotProduct_smul, hu, smul_zero]

/-- The E-graph in `ℝ²` with the single edge `(1, 0) → (0, 1)`. -/
noncomputable def oneEdge : EGraph 2 (Fin 2) where
  vertex i := Pi.single i 1
  vertex_injective i j h := by
    have := congrFun h i
    by_contra hij
    simp [Ne.symm hij] at this
  edges := {(0, 1)}
  fst_ne_snd e he := by
    rw [Finset.mem_singleton.1 he]
    decide

private theorem single_ne : (Pi.single 1 1 : Fin 2 → ℝ) ≠ Pi.single 0 1 := by
  intro h
  have := congrFun h 1
  simp at this

/-- A single edge lies on no directed cycle. -/
theorem oneEdge_not_isWeaklyReversible : ¬ oneEdge.network.IsWeaklyReversible := by
  intro h
  have hpath := h ⟨(0, 1), Finset.mem_singleton_self _⟩
  rcases Relation.ReflTransGen.cases_head hpath with h10 | ⟨c, ⟨r, hr, -⟩, -⟩
  · exact single_ne h10
  · have he : r.1 = (0, 1) := Finset.mem_singleton.1 r.2
    have : (Pi.single 0 1 : Fin 2 → ℝ) = Pi.single 1 1 := by
      change oneEdge.vertex r.1.1 = _ at hr
      rw [he] at hr
      exact hr
    exact single_ne this.symm

/-- The single edge has deficiency zero: two vertices, one component, and a one-dimensional
stoichiometric subspace. -/
theorem oneEdge_deficiency : oneEdge.deficiency = 0 := by
  have hS : oneEdge.network.stoichiometricSubspace =
      Submodule.span ℝ {(Pi.single 1 1 : Fin 2 → ℝ) - Pi.single 0 1} := by
    rw [RealExponentNetwork.stoichiometricSubspace]
    congr 1
    ext v
    constructor
    · rintro ⟨r, rfl⟩
      have he : r.1 = (0, 1) := Finset.mem_singleton.1 r.2
      change oneEdge.vertex r.1.2 - oneEdge.vertex r.1.1 = _
      rw [he]
      rfl
    · intro hv
      rw [Set.mem_singleton_iff.1 hv]
      exact ⟨⟨(0, 1), Finset.mem_singleton_self _⟩, rfl⟩
  have hdim : Module.finrank ℝ oneEdge.network.stoichiometricSubspace = 1 := by
    rw [hS]
    exact finrank_span_singleton (sub_ne_zero.2 single_ne)
  have hcomp : Nat.card (SimpleGraph.fromRel fun u v : Fin 2 => (u, v) ∈ oneEdge.edges
      ).ConnectedComponent = 1 := by
    refine SimpleGraph.card_connectedComponent_eq_one_iff.2
      ((SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, ⟨0⟩⟩)
    by_cases huv : u = v
    · rw [huv]
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromRel_adj]
      refine ⟨huv, ?_⟩
      fin_cases u <;> fin_cases v <;> simp_all [oneEdge]
  rw [EGraph.deficiency, hdim, hcomp]
  simp

/-- By `deficiencyZero`, for any positive weights the system of the single edge has no positive
steady state. -/
example (κ : Fin 2 × Fin 2 → ℝ) (hκ : ∀ e ∈ oneEdge.edges, 0 < κ e) (z : Fin 2 → ℝ)
    (hz : ∀ k, 0 < z k) : oneEdge.glvField κ 1 z ≠ 0 :=
  ((deficiencyZero oneEdge_deficiency hκ).2 oneEdge_not_isWeaklyReversible).1 z hz

end DomainsTest.Biology.Dynamics.ComplexBalancedGLV
