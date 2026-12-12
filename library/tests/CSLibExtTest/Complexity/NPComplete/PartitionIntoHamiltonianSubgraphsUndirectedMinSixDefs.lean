/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSixDefs
import Mathlib.Logic.Equiv.Fin.Rotate

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSix

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance) :
    partitionIntoHamiltonianSubgraphsUndirectedMinSixDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoHamiltonianSubgraphsUndirectedMinSixFeasible i := by
  simp [partitionIntoHamiltonianSubgraphsUndirectedMinSixDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance)
    (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The 6-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0`. -/
private abbrev c6 : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance := (6, [(0, 1), (1,
    2), (2, 3), (3, 4), (4, 5), (0, 5)])

/-- Rotating the 6-cycle follows its edges and returns to a vertex only after six steps. -/
private theorem c6_feasible : PartitionIntoHamiltonianSubgraphsUndirectedMinSixFeasible c6 := by
  refine ⟨finRotate 6, fun v => ⟨?_, ?_⟩⟩
  · rw [graph_adj]
    revert v
    show ∀ v : Fin 6, v ≠ finRotate 6 v ∧ (((v : ℕ), ((finRotate 6 v : Fin 6) : ℕ)) ∈
      ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)] : List (ℕ × ℕ)) ∨
        (((finRotate 6 v : Fin 6) : ℕ), (v : ℕ)) ∈
          ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)] : List (ℕ × ℕ)))
    decide
  · simp only [Equiv.Perm.coe_pow]
    revert v
    decide

/-- The 6-cycle is one cycle of length `6`: accepted. -/
example : partitionIntoHamiltonianSubgraphsUndirectedMinSixDec (bitEncode c6) = true := by
  have hw : WellFormed c6 := by unfold WellFormed; decide
  simp [partitionIntoHamiltonianSubgraphsUndirectedMinSixDec, bitDecode_bitEncode, hw, c6_feasible]

set_option synthInstance.maxSize 512 in
/-- On three vertices every cycle has length at most `3`, below `6`: the triangle is well formed
but rejected. -/
example :
    WellFormed ((3, [(0, 1), (1, 2), (0,
        2)]) : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance) ∧
    partitionIntoHamiltonianSubgraphsUndirectedMinSixDec
      (bitEncode ((3, [(0, 1), (1, 2), (0,
          2)]) : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance)) = false := by
  have h : ¬ PartitionIntoHamiltonianSubgraphsUndirectedMinSixFeasible
      ((3, [(0, 1), (1, 2), (0,
          2)]) : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance) := by
    rintro ⟨σ, hσ⟩
    have p1 : ∀ v, σ v ≠ v := fun v => by simpa using (hσ v).2 1 (by decide) (by decide)
    have p2 : ∀ v, σ (σ v) ≠ v := fun v => by
      simpa [pow_two] using (hσ v).2 2 (by decide) (by decide)
    have p3 : ∀ v, σ (σ (σ v)) ≠ v := fun v => by
      simpa [pow_succ] using (hσ v).2 3 (by decide) (by decide)
    have h1 := p1 0
    have h2 := p1 (σ 0)
    have h3 := p2 0
    have h4 := p1 (σ (σ 0))
    have h5 := p2 (σ 0)
    have h6 := p3 0
    revert h1 h2 h3 h4 h5 h6
    generalize σ 0 = a
    generalize σ a = b
    generalize σ b = c
    revert a b c
    show ∀ a b c : Fin 3, _
    decide
  exact ⟨by unfold WellFormed; decide,
    by simp [partitionIntoHamiltonianSubgraphsUndirectedMinSixDec, bitDecode_bitEncode, h]⟩

/-- An edge listed in both directions is malformed. -/
example :
    ¬ WellFormed ((2, [(0, 1), (1,
        0)]) : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoHamiltonianSubgraphsUndirectedMinSixDec [true] = false := by
  have h :
      bitDecode
        (α := PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance) [true] = none := rfl
  simp [partitionIntoHamiltonianSubgraphsUndirectedMinSixDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSix
