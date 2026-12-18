/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedPartition

/-! # CONSTRAINED PARTITION is NP-complete: consumer shapes, edge cases, and axioms -/

@[expose] public section

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition

-- The theorem in the exact form stated for the problem.
example :
    constrainedPartitionDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L constrainedPartitionDec :=
  constrainedPartition_npComplete

-- Membership in NP and NP-hardness as separate consumers.
example : constrainedPartitionDec ∈ Cslib.Complexity.NP :=
  constrainedPartition_npComplete.1

example : Cslib.Complexity.NPHard constrainedPartitionDec :=
  constrainedPartition_npComplete.2

-- Edge case: `a₀ ∉ S` is allowed and feasible when enough elements of `S` share `a₀`'s side.
example : constrainedPartitionDec (bitEncode (([1, 2, 3], 0, [1], 1) :
    ConstrainedPartitionInstance)) = true := by
  have hw : WellFormed (([1, 2, 3], 0, [1], 1) : ConstrainedPartitionInstance) := by
    unfold WellFormed; decide
  have hf : ConstrainedPartitionFeasible (([1, 2, 3], 0, [1], 1) :
      ConstrainedPartitionInstance) :=
    ⟨{0, 1}, by decide, by decide, by decide⟩
  simp [constrainedPartitionDec, bitDecode_bitEncode, hw, hf]

-- Edge case: `a₀` may lie on the `A \ A'` side (`a₀ ∉ A'`), and elements of `S` outside `A'`
-- count as lying on the same side as `a₀`.
example : constrainedPartitionDec (bitEncode (([1, 2, 3], 0, [1], 1) :
    ConstrainedPartitionInstance)) = true := by
  have hw : WellFormed (([1, 2, 3], 0, [1], 1) : ConstrainedPartitionInstance) := by
    unfold WellFormed; decide
  have hf : ConstrainedPartitionFeasible (([1, 2, 3], 0, [1], 1) :
      ConstrainedPartitionInstance) :=
    ⟨{2}, by decide, by decide, by decide⟩
  simp [constrainedPartitionDec, bitDecode_bitEncode, hw, hf]

-- Edge case: empty `A` is malformed and rejected.
example : constrainedPartitionDec (bitEncode (([], 0, [], 1) :
    ConstrainedPartitionInstance)) = false := by
  have hw : ¬ WellFormed (([], 0, [], 1) : ConstrainedPartitionInstance) := by
    unfold WellFormed; decide
  simp [constrainedPartitionDec, bitDecode_bitEncode, hw]

-- Edge case: empty `S` with positive `K` is well-formed but infeasible.
example : WellFormed (([2, 2], 0, [], 1) : ConstrainedPartitionInstance) ∧
    constrainedPartitionDec (bitEncode (([2, 2], 0, [], 1) :
      ConstrainedPartitionInstance)) = false := by
  have hf : ¬ ConstrainedPartitionFeasible (([2, 2], 0, [], 1) :
      ConstrainedPartitionInstance) := by
    rintro ⟨A', -, -, hcard⟩
    simp at hcard
  exact ⟨by unfold WellFormed; decide,
    by simp [constrainedPartitionDec, bitDecode_bitEncode, hf]⟩

-- Edge case: empty bitstring fails to decode and is rejected.
example : constrainedPartitionDec [] = false := by
  have h : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConstrainedPartitionInstance) [] = none := rfl
  simp [constrainedPartitionDec, h]

#print axioms constrainedPartition_npComplete

end
