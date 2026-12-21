/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.EnsembleComputationDefs

/-!
# ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3: definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.EnsembleComputationNonDisjointWanted` use, moved here from that
module so that their proofs can import them from `CSLibExt`.

INSTANCE: a collection `C` of subsets of a finite set `A`, each `c ∈ C` with `|c| ≤ 3`, and a
positive integer `J`. QUESTION: is there a sequence `S = (z₁ ← x₁ ∪ y₁, ..., zⱼ ← xⱼ ∪ yⱼ)` of
`j ≤ J` union operations, where each `xᵢ` and `yᵢ` is either `{a}` for some `a ∈ A` or `zₖ`
for some `k < i`, such that for every subset `c ∈ C` there exists some `zᵢ`, `1 ≤ i ≤ j`, that is
identical to `c`? Unlike ENSEMBLE COMPUTATION, `xᵢ` and `yᵢ` need not be disjoint.

The instance type `EnsembleComputationInstance`, `toSubset` and `operandValue` are those of
ENSEMBLE COMPUTATION (`CSLibExt.Complexity.NPComplete.EnsembleComputationDefs`), used
directly; `WellFormed` is that module's well-formedness strengthened by the restriction
`|c| ≤ 3`; the question is that module's `EnsembleComputationFeasible` without its disjointness
conjunct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO9] ENSEMBLE COMPUTATION, comment
("Remains NP-complete even if each `c ∈ C` satisfies `|c| ≤ 3`. The analogous problem in which
`xᵢ` and `yᵢ` need not be disjoint for `1 ≤ i ≤ j` is also NP-complete under the same
restriction"); the entry's reference is "[Garey and Johnson, ——]. Transformation from VERTEX
COVER (see Section 3.2.2)", the book's Theorem 3.6.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnsembleComputationNonDisjoint

open MetaMathlibExt.Complexity.NPComplete.EnsembleComputation
  (EnsembleComputationInstance toSubset operandValue)

/-- Well-formedness of an instance: a well-formed ENSEMBLE COMPUTATION instance (every member of
`C` a strictly increasing list of elements of `A`, no member listed twice, `0 < J`) in which every
member of `C` has at most three elements. -/
def WellFormed (i : EnsembleComputationInstance) : Prop :=
  EnsembleComputation.WellFormed i ∧ ∀ c ∈ i.2.1, c.length ≤ 3

/-- A sequence of `j ≤ J` union operations `zₜ ← xₜ ∪ yₜ`, each operand a singleton or an
earlier result (operands need not be disjoint), such that every member of `C` equals some
`zₜ`. -/
def EnsembleComputationNonDisjointFeasible (i : EnsembleComputationInstance) : Prop :=
  ∃ j ≤ i.2.2, ∃ z : Fin j → Finset (Fin i.1), ∃ x y : Fin j → Fin i.1 ⊕ Fin j,
    (∀ t k, x t = .inr k → k < t) ∧ (∀ t k, y t = .inr k → k < t) ∧
    (∀ t, z t = operandValue z (x t) ∪ operandValue z (y t)) ∧
    ∀ c ∈ i.2.1, ∃ t, z t = toSubset i.1 c

open Classical in
/-- ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3, as a decision problem
over bitstrings. -/
noncomputable def ensembleComputationNonDisjointDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := EnsembleComputationInstance) x with
  | some i => decide (WellFormed i ∧ EnsembleComputationNonDisjointFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.EnsembleComputationNonDisjoint
