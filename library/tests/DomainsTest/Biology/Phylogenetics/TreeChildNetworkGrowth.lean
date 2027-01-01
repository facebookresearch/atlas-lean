/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeChildNetworkGrowth

/-!
# Tests for the growth of the number of node-labelled tree-child networks

The network with a root and one leaf is tree-child, a network with three non-root vertices has two
leaves or reticulations in all, no network has four non-root vertices, and for one non-root vertex
the two ways of counting networks agree. The last example computes a value of the growth scale.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.TreeChildNetworkGrowth

open WantedExt.Biology.TreeChildNetworkGrowthWanted

/-- The network with a root and one leaf. -/
def edge : Digraph (Option (Fin 1)) := ⟨fun u v => u = none ∧ v = some 0⟩

theorem inDegree_edge (v : Option (Fin 1)) : inDegree edge v = if v = none then 0 else 1 := by
  classical
  have h : edge.parentsOf v = if v = none then ∅ else {none} := by
    ext u
    rw [Digraph.mem_parentsOf]
    rcases v with _ | v <;> simp [edge, Subsingleton.elim _ (0 : Fin 1)]
  rw [inDegree]
  convert congrArg Finset.card h
  split_ifs <;> rfl

theorem outDegree_edge (v : Option (Fin 1)) : outDegree edge v = if v = none then 1 else 0 := by
  rcases v with _ | v
  · rw [outDegree, ite_eq_left rfl, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (a.2.2.trans b.2.2.symm)⟩, ⟨some 0, rfl, rfl⟩⟩
  · rw [outDegree, ite_eq_right (by simp)]
    have : IsEmpty {w // edge.Adj (some v) w} := ⟨fun w => by simpa [edge] using w.2.1⟩
    exact Nat.card_of_isEmpty

theorem isTreeChild_edge : IsTreeChild 1 edge := by
  refine ⟨fun v hv => ?_, by simp [inDegree_edge], by simp [outDegree_edge], fun v => ?_,
    fun v hv => ?_, fun v hv => ⟨some 0, ?_, by simp [inDegree_edge]⟩⟩
  · obtain ⟨u, h1, h2⟩ := Relation.TransGen.head'_iff.1 hv
    obtain ⟨w, -, h3⟩ := Relation.TransGen.tail'_iff.1 hv
    exact Option.some_ne_none _ (h3.2.symm.trans h1.1)
  · rcases v with _ | v
    · exact .refl
    · exact .single ⟨rfl, congrArg some (Subsingleton.elim _ _)⟩
  · simp [inDegree_edge, outDegree_edge, hv]
  · rw [outDegree_edge] at hv
    exact ⟨by simpa using hv, rfl⟩

section

variable (Ai : ℝ → ℝ) (hAi : ∀ x, HasDerivAt Ai (deriv Ai x) x)
  (hAiODE : ∀ x, HasDerivAt (deriv Ai) (x * Ai x) x)
  (hAiZero : Ai 0 = 1 / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)))
  (hAiDerivZero : deriv Ai 0 = -1 / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3)))
  (a₁ : ℝ) (ha₁ : IsGreatest {x : ℝ | Ai x = 0} a₁)

include hAi hAiODE hAiZero hAiDerivZero ha₁

example : leafCount edge + reticulationCount edge = 1 := by
  have h := (nodeLabelledCount_growth Ai hAi hAiODE hAiZero hAiDerivZero a₁ ha₁).1 1 edge
    isTreeChild_edge
  omega

example (G : Digraph (Option (Fin 3))) (hG : IsTreeChild 3 G) :
    leafCount G + reticulationCount G = 2 := by
  have h := (nodeLabelledCount_growth Ai hAi hAiODE hAiZero hAiDerivZero a₁ ha₁).1 3 G hG
  omega

example : nodeLabelledCount 4 = 0 :=
  (nodeLabelledCount_growth Ai hAi hAiODE hAiZero hAiDerivZero a₁ ha₁).2.1 4 ⟨2, rfl⟩

example : nodeLabelledCount 1 = leafLabelledCount 1 0 := by
  have h := (nodeLabelledCount_growth Ai hAi hAiODE hAiZero hAiDerivZero a₁ ha₁).2.2.1 1 odd_one
  norm_num at h
  exact h

end

example : growthScale 4 = 3 / Real.exp 5 * 4 ^ 5 := by
  rw [growthScale]
  norm_num

end DomainsTest.Biology.Phylogenetics.TreeChildNetworkGrowth
