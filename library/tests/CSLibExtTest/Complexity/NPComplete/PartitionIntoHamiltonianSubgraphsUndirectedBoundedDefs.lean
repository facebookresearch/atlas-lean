/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBoundedDefs
import Mathlib.GroupTheory.Perm.Fin

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible i := by
  simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance)
    (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev tri (K : ℕ) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance := (3, [(0,
    1), (1, 2), (0, 2)], K)

/-- Rotating the triangle is one cycle through its edges. -/
private theorem tri_feasible (K : ℕ) (hK : 1 ≤ K) :
    PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible (tri K) := by
  refine ⟨finRotate 3, fun v => ⟨?_, ?_⟩, ?_⟩
  · rw [graph_adj]
    revert v
    show ∀ v : Fin 3, v ≠ finRotate 3 v ∧ (((v : ℕ), ((finRotate 3 v : Fin 3) : ℕ)) ∈
      ([(0, 1), (1, 2), (0, 2)] : List (ℕ × ℕ)) ∨
        (((finRotate 3 v : Fin 3) : ℕ), (v : ℕ)) ∈ ([(0, 1), (1, 2), (0, 2)] : List (ℕ × ℕ)))
    decide
  · revert v
    show ∀ v : Fin 3, finRotate 3 (finRotate 3 v) ≠ v
    decide
  · rw [(isCycle_finRotate (n := 1)).cycleFactorsFinset_eq_singleton,
      Finset.card_singleton]
    exact hK

/-- The triangle is one Hamiltonian cycle: accepted with bound `1`. -/
example : partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (bitEncode (tri 1)) = true := by
  have hw : WellFormed (tri 1) := by unfold WellFormed; decide
  simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode, hw,
    tri_feasible 1 le_rfl]

/-- An end of the path `0 - 1 - 2` has one neighbour, which would be both its successor and
its predecessor on its cycle, a cycle of length `2`: rejected for any bound. -/
example :
    WellFormed ((3, [(0, 1), (1, 2)],
        1) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) ∧
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec
      (bitEncode ((3, [(0, 1), (1, 2)],
          1) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance)) = false := by
  have h : ¬ PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible
      ((3, [(0, 1), (1, 2)], 1) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) := by
    rintro ⟨σ, hσ, -⟩
    have only : ∀ w : Fin 3,
        (Graph ((3, [(0, 1), (1, 2)],
            1) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance)).Adj 0 w → w = 1 := by
      intro w hw
      rw [graph_adj] at hw
      revert hw
      revert w
      show ∀ w : Fin 3, 0 ≠ w ∧ (((0 : ℕ), (w : ℕ)) ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ)) ∨
        ((w : ℕ), (0 : ℕ)) ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ))) → w = 1
      decide
    have e0 : σ 0 = 1 := only _ (hσ 0).1
    have hp := (hσ (σ.symm 0)).1
    rw [Equiv.apply_symm_apply] at hp
    have e1 : σ.symm 0 = 1 := only _ hp.symm
    have : σ 1 = 0 := by rw [← e1, Equiv.apply_symm_apply]
    exact (hσ 0).2 (by rw [e0, this])
  exact ⟨by unfold WellFormed; decide,
    by simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode, h]⟩

/-- Two disjoint triangles with bound `K`. -/
private abbrev twoTri (K : ℕ) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance :=
  (6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)], K)

/-- The bound counts cycles: two disjoint triangles need two cycles, since a single cycle through
`0` stays in the first triangle and never reaches `3`. -/
example : WellFormed (twoTri 1) ∧
    ¬ PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible (twoTri 1) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rintro ⟨σ, hσ, hcard⟩
  have hfix : ∀ v, σ v ≠ v := fun v e => (hσ v).1.ne e.symm
  have stay : ∀ w : Fin 6, (w : ℕ) < 3 → ((σ w : Fin 6) : ℕ) < 3 := by
    intro w hw
    have h := (hσ w).1
    rw [graph_adj] at h
    revert h hw
    generalize σ w = x
    revert w x
    show ∀ w x : Fin 6, (w : ℕ) < 3 → w ≠ x ∧ (((w : ℕ), (x : ℕ)) ∈
      ([(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)] : List (ℕ × ℕ)) ∨
        ((x : ℕ), (w : ℕ)) ∈ ([(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)] : List (ℕ × ℕ))) →
      (x : ℕ) < 3
    decide
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero, Equiv.Perm.cycleFactorsFinset_eq_empty_iff] at h0
    exact hfix 0 (by rw [h0]; rfl)
  · obtain ⟨τ, hτ⟩ := Finset.card_eq_one.mp h1
    have hc := (Equiv.Perm.cycleFactorsFinset_eq_singleton_iff.mp hτ).1
    obtain ⟨i, -, hi⟩ := (hc.sameCycle (hfix 0) (hfix 3)).exists_pow_eq'
    have key : ∀ j : ℕ, (((σ ^ j) 0 : Fin 6) : ℕ) < 3 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact stay _ ih
    have := key i
    rw [hi] at this
    exact absurd this (by decide)

/-- An edge listed in both directions is malformed, although the triangle is still one cycle. -/
example : PartitionIntoHamiltonianSubgraphsUndirectedBoundedFeasible
      ((3, [(0, 1), (1, 0), (1, 2), (0, 2)],
          1) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) ∧
    ¬ WellFormed ((3, [(0, 1), (1, 0), (1, 2), (0, 2)],
        1) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) := by
  refine ⟨⟨finRotate 3, fun v => ⟨?_, ?_⟩, ?_⟩, by unfold WellFormed; decide⟩
  · rw [graph_adj]
    revert v
    show ∀ v : Fin 3, v ≠ finRotate 3 v ∧ (((v : ℕ), ((finRotate 3 v : Fin 3) : ℕ)) ∈
      ([(0, 1), (1, 0), (1, 2), (0, 2)] : List (ℕ × ℕ)) ∨
        (((finRotate 3 v : Fin 3) : ℕ), (v : ℕ)) ∈ ([(0, 1), (1, 0), (1, 2), (0,
            2)] : List (ℕ × ℕ)))
    decide
  · revert v
    show ∀ v : Fin 3, finRotate 3 (finRotate 3 v) ≠ v
    decide
  · rw [(isCycle_finRotate (n := 1)).cycleFactorsFinset_eq_singleton,
      Finset.card_singleton]

/-- The bound must be positive. -/
example : ¬ WellFormed (tri 0) := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoHamiltonianSubgraphsUndirectedBoundedDec [true] = false := by
  have h :
      bitDecode
        (α := PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) [true] = none := rfl
  simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded
