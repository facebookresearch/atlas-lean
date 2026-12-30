/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DefectiveConcentratorMemNP

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveConcentrator

open DirectedTwoDisjointConnectingPaths (IsDirectedPath)

example : defectiveConcentratorDec ∈ Cslib.Complexity.NP := defectiveConcentrator_mem_NP

/-- There is no obstruction with zero sources, even with no outputs. -/
example : IsConcentrator (0, [], [], []) := by
  intro S h _
  have empty : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by simpa using h hv
  subst S
  by_contra hn
  obtain ⟨_, _, _, _, hl, _⟩ := (not_routing_iff_cut (V := ∅) (E := []) (S := ∅) (O := [])
    (by simp) (by simp) (fun _ h => by cases h <;> simp_all)).mp hn
  simp at hl

/-- In the cut criterion, unlike in a well-formed instance, terminals can coincide.
The one-vertex path then rules out a cut of size zero. -/
example : ∃ P : Fin ({0} : Finset ℕ).card → List ℕ,
    (∀ j, ∃ s ∈ ({0} : Finset ℕ), ∃ t ∈ [0], IsDirectedPath [] s t (P j)) ∧
    ∀ j k, j ≠ k → (P j).Disjoint (P k) := by
  by_contra hn
  obtain ⟨R, C, _, _, hl, hR, hS, _⟩ := (not_routing_iff_cut (V := {0}) (E := [])
    (S := {0}) (O := [0]) (by decide) (by simp) (fun _ h => by cases h <;> simp_all)).mp hn
  have hzero : C.card = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)
  have hmem := hS (Finset.mem_singleton_self 0)
  rw [Finset.card_eq_zero.mp hzero, Finset.union_empty] at hmem
  exact hR 0 hmem (by simp)

/-- The output can itself be the cut: both inputs have a path but cannot share its endpoint. -/
example : DefectiveConcentratorFeasible (4, [(0, 2), (1, 2)], [0, 1], [2, 3]) := by
  let E : List (ℕ × ℕ) := [(0, 2), (1, 2)]
  have ac (v : ℕ) : ¬ Relation.TransGen (fun u w => (u, w) ∈ E) v v := by
    intro loop
    have lt : (fun u w => (u, w) ∈ E) ≤ (· < ·) := by
      intro u w h
      simp only [E, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      omega
    exact (lt_irrefl v) (Relation.transGen_minimal lt v v loop)
  intro h
  apply (not_routing_iff_cut (S := {0, 1}) (V := {0, 1, 2}) (O := [2, 3])
    (by decide) (by decide) ac).mpr _ (h _ (by decide) (by decide))
  exact ⟨{0, 1}, {2}, by decide, by decide, by decide, by decide, by decide, by decide⟩

end MetaMathlibExt.Complexity.NPComplete.DefectiveConcentrator
