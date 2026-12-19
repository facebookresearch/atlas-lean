/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.SteinerMinCut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/-! # Steiner cuts in a triangle with one heavy edge -/

namespace Cslib.Algorithms.Lean.Graph

open Finset
open MathlibExt.Combinatorics.Optimization.ConstrainedForest (cutEdges)

example : IsSteinerCut ({0, 1} : Finset (Fin 3)) {1, 2} := by unfold IsSteinerCut; decide
example : ¬ IsSteinerCut ({0, 1} : Finset (Fin 3)) {2} := by unfold IsSteinerCut; decide
example : ¬ IsSteinerCut ({0, 1} : Finset (Fin 3)) {0, 1} := by unfold IsSteinerCut; decide
example (S : Finset (Fin 3)) : ¬ IsSteinerCut {0} S := by
  simp [IsSteinerCut, Finset.Nonempty]

private def weight (e : Sym2 (Fin 3)) : ℝ := if e = s(0, 1) then 4 else 1

example : 0 < steinerMinCutValue ⊤ weight {0, 1} (by decide) := by
  apply steinerMinCutValue_pos _ _ SimpleGraph.connected_top
  intro e _
  unfold weight
  split <;> norm_num

-- Enumerate the boundary independently by taking the product of the two sides.
private theorem triangle_cost (S : Finset (Fin 3)) :
    ∑ e ∈ cutEdges ⊤ S, weight e =
      (↑(∑ e ∈ (S ×ˢ Sᶜ).image (fun p => s(p.1, p.2)), if e = s(0, 1) then 4 else 1 : ℕ) : ℝ) := by
  have edges : cutEdges ⊤ S = (S ×ˢ Sᶜ).image (fun p => s(p.1, p.2)) := by
    ext e
    simp only [cutEdges, mem_filter, SimpleGraph.mem_edgeFinset, mem_image, mem_product, mem_compl]
    constructor
    · rintro ⟨-, u, hu, v, hv, rfl⟩
      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨(SimpleGraph.top_adj u v).mpr (fun heq => hv (heq ▸ hu)), u, hu, v, hv, rfl⟩
  rw [edges, Nat.cast_sum]
  exact sum_congr rfl fun e _ => by unfold weight; split <;> norm_num

-- The cut isolating 2 has weight 2. Separating 0 and 1 costs 5, not 2.
private theorem pair_cost : steinerMinCutValue ⊤ weight {0, 1} (by decide) = 5 := by
  apply (steinerMinCutValue_isLeast ⊤ weight (R := {0, 1}) (by decide)).unique
  constructor
  · exact ⟨{1, 2}, by unfold IsSteinerCut; decide, by rw [triangle_cost]; norm_cast⟩
  · rintro _ ⟨S, hS, rfl⟩
    rw [triangle_cost]
    norm_cast
    unfold IsSteinerCut at hS
    revert S
    decide

example : minSTCutValue (fun S => ∑ e ∈ cutEdges ⊤ S, weight e) 0 1 (by decide) = 5 := by
  rw [← steinerMinCutValue_pair]
  exact pair_cost

private theorem global_cost : steinerMinCutValue ⊤ weight univ (by decide) = 2 := by
  apply (steinerMinCutValue_univ ⊤ weight (by decide)).unique
  constructor
  · exact ⟨{2}, by decide, by decide, by rw [triangle_cost]; norm_cast⟩
  · rintro _ ⟨S, hS, hSc, rfl⟩
    rw [triangle_cost]
    norm_cast
    revert S
    decide

-- The singleton may be the complement. A singleton alone does not guarantee minimality.
example : IsTrivialGlobalMinCut ⊤ weight {0, 1} := by
  rw [isTrivialGlobalMinCut_iff ⊤ weight (by decide) (by decide) (by decide), global_cost,
    triangle_cost]
  norm_cast

example : ¬ IsTrivialGlobalMinCut ⊤ weight {0} := by
  rw [isTrivialGlobalMinCut_iff ⊤ weight (by decide) (by decide) (by decide), global_cost,
    triangle_cost]
  norm_cast

end Cslib.Algorithms.Lean.Graph
