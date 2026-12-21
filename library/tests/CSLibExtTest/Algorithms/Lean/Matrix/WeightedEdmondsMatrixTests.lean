/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Matrix.WeightedEdmondsMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Weighted Edmonds matrix tests

Check asymmetric entries, a zero-weight edge, the legal and illegal permutation products,
a strict minimum versus a tie, and the cases of no matching and the empty graph.
-/

open scoped BigOperators

namespace Cslib.Algorithms.Lean.Matrix

private abbrev oneEdge (i j : Fin 2) : Prop := i = 0 ∧ j = 1

-- A weight-zero edge has entry one. The transposed pair is missing, not just weight zero.
example : weightedEdmondsMatrix oneEdge (fun _ => 0) 0 1 = 1 ∧
    weightedEdmondsMatrix oneEdge (fun _ => 0) 1 0 = 0 := by
  decide +kernel

example : weightedEdmondsMatrix oneEdge (fun _ => 3) 0 1 = 8 := by decide +kernel

private abbrev full (_ _ : Fin 2) : Prop := True
private def differentWeights (e : EdmondsEdge full) : ℕ :=
  if e.val.1 = e.val.2 then 1 else if e.val.1 = 0 then 2 else 3

private def straight : EdmondsPerfectMatching full := ⟨Equiv.refl _, fun _ => trivial⟩
private def crossed : EdmondsPerfectMatching full := ⟨Equiv.swap 0 1, fun _ => trivial⟩

private theorem not_same : crossed ≠ straight := by
  intro h
  have he := congrArg (fun m : EdmondsPerfectMatching full => m.val 0) h
  norm_num [crossed, straight, Equiv.swap_apply_def] at he

private theorem two_choices (m : EdmondsPerfectMatching full) : m = straight ∨ m = crossed := by
  have finTwo : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  have at0 := finTwo (m.val 0)
  have at1 := finTwo (m.val 1)
  have hne : m.val 0 ≠ m.val 1 := m.val.injective.ne (by decide)
  rcases at0 with h₀ | h₀ <;> rcases at1 with h₁ | h₁
  · exact (hne (h₀.trans h₁.symm)).elim
  · left
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [straight, h₀, h₁]
  · right
    apply Subtype.ext
    ext i
    fin_cases i <;> norm_num [crossed, Equiv.swap_apply_def, h₀, h₁]
  · exact (hne (h₀.trans h₁.symm)).elim

private theorem straight_weight : edmondsMatchingWeight full differentWeights straight = 2 := by
  decide +kernel

private theorem crossed_weight : edmondsMatchingWeight full differentWeights crossed = 5 := by
  decide +kernel

-- Positive and negative controls for strict isolation on the same graph with two matchings.
example : IsIsolatingEdmondsWeight full differentWeights := by
  apply (isIsolatingEdmondsWeight_iff full differentWeights).mpr
  use straight
  intro m hm
  rcases two_choices m with hs | hc
  · exact (hm hs).elim
  · subst m
    rw [straight_weight, crossed_weight]
    decide

example : ¬ IsIsolatingEdmondsWeight full (fun _ => 0) := by
  intro h
  obtain ⟨m, hm⟩ := (isIsolatingEdmondsWeight_iff full (fun _ => 0)).mp h
  rcases two_choices m with hm' | hm'
  · subst m
    simpa [edmondsMatchingWeight] using hm crossed not_same
  · subst m
    simpa [edmondsMatchingWeight] using hm straight not_same.symm

example : (∏ j, weightedEdmondsMatrix full differentWeights (crossed.val j) j) = 32 := by
  rw [weightedEdmondsMatrix_prod_matching, crossed_weight]
  decide

example : (∏ j, weightedEdmondsMatrix oneEdge (fun _ => 3) ((Equiv.swap 0 1) j) j) = 0 := by
  apply weightedEdmondsMatrix_prod_nonmatching
  intro h
  have h₀ := h 0
  norm_num [oneEdge, Equiv.swap_apply_def] at h₀

private abbrev noEdges {n : ℕ} (_ _ : Fin n) : Prop := False

example : ¬ IsIsolatingEdmondsWeight (noEdges (n := 1)) (fun _ => 0) := by
  rintro ⟨m, _, _⟩
  exact m.property 0

example : IsIsolatingEdmondsWeight (noEdges (n := 0)) (fun _ => 0) := by
  apply (isIsolatingEdmondsWeight_iff _ _).mpr
  exact ⟨⟨Equiv.refl _, Fin.elim0⟩, fun m hn => (hn (Subsingleton.elim _ _)).elim⟩

example : (weightedEdmondsMatrix (noEdges (n := 0)) (fun _ => 0)).det = 1 :=
  _root_.Matrix.det_isEmpty

end Cslib.Algorithms.Lean.Matrix
