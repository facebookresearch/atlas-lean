/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.BirthHybridizationPrior.NetworkStructure

/-!
# Tests for the structure of the stopped birth–hybridization network

An explicit history: a split at time `1`, then a merge of the two lineages at time `2` with weight
`1 / 4`, then splits of the first lineage at every later integer time.
-/

namespace DomainsTest.Biology.Phylogenetics.BirthHybridizationPrior.NetworkStructure

open WantedExt.Biology.BirthHybridizationPriorWanted

/-- A split, a merge of the two lineages, then splits, one time unit apart. -/
private noncomputable def ω : History := fun n =>
  (1, if n = 1 then .inr (0, 1, 1 / 4) else .inl 0)

/-- After the split, two lineages start at vertex `1`. -/
private lemma grow_one : grow ω 1 = ⟨[1, 1], [(0, 1, 1)], [0, 1]⟩ := by
  simp [grow, advance, initialState, arrival, ω]

/-- After the merge, one lineage starts at vertex `2`, which has two edges from vertex `1`. -/
private lemma grow_two :
    grow ω 2 = ⟨[2], [(0, 1, 1), (1, 2, 1 / 4), (1, 2, 3 / 4)], [0, 1, 2]⟩ := by
  rw [grow, grow_one]
  norm_num [advance, arrival, ω, Finset.sum_range_succ]

/-- The network at time `5 / 2`: ages run backwards from the present and the lineage gets a tip. -/
example : closeAt (5 / 2) (grow ω 2) =
    ([5 / 2, 3 / 2, 1 / 2, 0], [(0, 1, 1), (1, 2, 1 / 4), (1, 2, 3 / 4), (2, 3, 1)]) := by
  rw [grow_two]
  norm_num [closeAt, tipEdges]

/-- Vertex `2` is a reticulation: two edges into it, of total weight `1`, and one out of it. -/
example : inDegree (closeAt (5 / 2) (grow ω 2)).2 2 = 2 ∧
    outDegree (closeAt (5 / 2) (grow ω 2)).2 2 = 1 ∧
    inWeight (closeAt (5 / 2) (grow ω 2)).2 2 = 1 := by
  rw [grow_two]
  norm_num [closeAt, tipEdges, inDegree, outDegree, inWeight]

/-- Hence it is not a species tree. -/
example : ¬ IsSpeciesTree (closeAt (5 / 2) (grow ω 2)) := by
  intro h
  have h2 := h 2 (by simp [closeAt, grow_two])
  simp [incoming, closeAt, tipEdges, grow_two] at h2

private lemma one_le_length (n : ℕ) : 1 ≤ (grow ω n).active.length := by
  cases n with
  | zero => simp [grow, initialState]
  | succ n =>
    rw [grow]
    rcases (ω n).2 with i | ⟨i, j, γ⟩ <;> simp [advance]

/-- The waiting times are positive and the events are valid. -/
private lemma valid (n : ℕ) : 0 < (ω n).1 ∧ ValidEvent (grow ω n).active.length (ω n).2 := by
  refine ⟨one_pos, ?_⟩
  by_cases h : n = 1
  · subst h
    rw [grow_one]
    norm_num [ω, ValidEvent]
  · simp only [ω, h, ite_false, ValidEvent]
    exact one_le_length n

/-- So the network at time `5 / 2` is a species network with the single tip `3`. -/
example : IsSpeciesNetwork (5 / 2) (closeAt (5 / 2) (grow ω 2)) ∧
    tips (closeAt (5 / 2) (grow ω 2)) = {3} := by
  have h := (wellFormed_grow valid 2).isSpeciesNetwork_closeAt (t₀ := 5 / 2)
    (by norm_num [arrival, ω, Finset.sum_range_succ])
  refine ⟨h.1, h.2.trans ?_⟩
  rw [grow_two]
  rfl

/-- It has parallel branches, at this time and after any later event. -/
example (n : ℕ) : HasParallelBranches (closeAt (5 / 2) (grow ω (n + 2))) :=
  hasParallelBranches_closeAt (fun n _ => (valid n).2) ⟨(0, 1, 1 / 4), by simp [ω]⟩ (5 / 2)
    (by omega)

end DomainsTest.Biology.Phylogenetics.BirthHybridizationPrior.NetworkStructure
