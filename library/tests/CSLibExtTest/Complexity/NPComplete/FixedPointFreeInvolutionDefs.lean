/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FixedPointFreeInvolutionDefs
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FixedPointFreeInvolution

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FixedPointFreeInvolutionInstance) :
    fixedPointFreeInvolutionDec (bitEncode i) = true ↔
      WellFormed i ∧ FixedPointFreeInvolutionFeasible i := by
  simp [fixedPointFreeInvolutionDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph: distinct vertices with the edge listed in either
orientation. -/
private theorem adj_iff {n : ℕ} (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- A walk between distinct vertices starts with an edge at its first vertex. -/
private theorem first_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : u ≠ v) : ∃ w, G.Adj u w ∧ s(u, w) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha p => exact ⟨_, ha, by simp⟩

/-- The edge `0 - 1`. -/
private abbrev k2 : FixedPointFreeInvolutionInstance := (2, [(0, 1)])

/-- The triangle. -/
private abbrev k3 : FixedPointFreeInvolutionInstance := (3, [(0, 1), (0, 2), (1, 2)])

/-- Swapping the ends of the edge is an automorphism. -/
private def swapIso : Graph k2 ≃g Graph k2 where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' := fun {a b} => by
    unfold Graph
    rw [adj_iff, adj_iff]
    fin_cases a <;> fin_cases b <;> decide

/-- The swap is a fixed-point-free involution of the edge. -/
private theorem k2_feasible : FixedPointFreeInvolutionFeasible k2 := by
  refine ⟨swapIso, orderOf_eq_prime ?_ ?_, fun v => by fin_cases v <;> decide⟩
  · ext v
    rw [pow_two, RelIso.mul_apply]
    fin_cases v <;> rfl
  · intro h
    have := DFunLike.congr_fun h 0
    exact absurd this (by decide)

/-- A permutation of three points that is its own inverse fixes a point. -/
private theorem perm3 : ∀ g : Equiv.Perm (Fin 3), (∀ v, g (g v) = v) → ∃ v, g v = v := by
  decide

/-- Every involution of the triangle fixes a vertex. -/
private theorem k3_infeasible : ¬ FixedPointFreeInvolutionFeasible k3 := by
  rintro ⟨f, hf, hfix⟩
  have h2 : f ^ 2 = 1 := hf ▸ pow_orderOf_eq_one f
  obtain ⟨v, hv⟩ := perm3 f.toEquiv fun v => by
    have := DFunLike.congr_fun h2 v
    rw [pow_two, RelIso.mul_apply] at this
    exact this
  exact hfix v hv

/-- The decision problem accepts the encoding of `k2`. -/
example : fixedPointFreeInvolutionDec (bitEncode k2) = true := by
  have hw : WellFormed k2 := by unfold WellFormed; decide
  simp [fixedPointFreeInvolutionDec, bitDecode_bitEncode, hw, k2_feasible]

/-- It rejects the encoding of the well-formed triangle. -/
example : WellFormed k3 ∧ fixedPointFreeInvolutionDec (bitEncode k3) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [fixedPointFreeInvolutionDec, bitDecode_bitEncode, k3_infeasible]

/-- The order condition matters: the identity has order `1`, not `2`. -/
example : orderOf (1 : Graph k2 ≃g Graph k2) ≠ 2 := by simp

/-- The edge listed in both orientations. -/
private abbrev both : FixedPointFreeInvolutionInstance := (2, [(0, 1), (1, 0)])

/-- Swapping the two vertices is an automorphism of `both` too. -/
private def swapIso' : Graph both ≃g Graph both where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' := fun {a b} => by
    unfold Graph
    rw [adj_iff, adj_iff]
    fin_cases a <;> fin_cases b <;> decide

/-- Malformed: the edge listed in both orientations. The graph is still the edge, so the
feasibility predicate alone accepts the instance. -/
example : FixedPointFreeInvolutionFeasible both ∧ ¬ WellFormed both := by
  refine ⟨⟨swapIso', orderOf_eq_prime ?_ ?_, fun v => by fin_cases v <;> decide⟩,
    by unfold WellFormed; decide⟩
  · ext v
    rw [pow_two, RelIso.mul_apply]
    fin_cases v <;> rfl
  · intro h
    have := DFunLike.congr_fun h 0
    exact absurd this (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : fixedPointFreeInvolutionDec [true] = false := by
  have h : bitDecode (α := FixedPointFreeInvolutionInstance) [true] = none := rfl
  simp [fixedPointFreeInvolutionDec, h]

end MetaMathlibExt.Complexity.NPComplete.FixedPointFreeInvolution
