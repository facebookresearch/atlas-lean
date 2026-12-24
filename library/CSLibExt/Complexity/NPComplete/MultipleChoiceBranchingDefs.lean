/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Logic.Relation

/-!
# MULTIPLE CHOICE BRANCHING: definitions

INSTANCE: a directed graph `G = (V, A)`, a weight `w(a) ∈ Z⁺` for each arc `a ∈ A`, a partition
of `A` into disjoint sets `A₁, A₂, ..., Aₘ`, and a positive integer `K`. QUESTION: is there a
subset `A' ⊆ A` with `∑_{a ∈ A'} w(a) ≥ K` such that no two arcs in `A'` enter the same vertex,
`A'` contains no cycles, and `A'` contains at most one arc from each of the `Aᵢ`,
`1 ≤ i ≤ m`?

Vertices are `0, ..., n - 1`. Each arc carries the index of its partition class, so the classes
`Aᵢ` (arcs with equal class index) are disjoint and cover `A`. `A'` is a sublist of the arc
list. "No cycles" is the absence of a directed cycle: no vertex reaches itself by a nonempty
`Relation.TransGen` path along arcs of `A'`. Weights use the canonical binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingMemNP`, and the polynomial-time many-one
reduction from SAT in
`CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingSatDecPolyManyOneRedMultipleChoiceBranching`.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND11] MULTIPLE CHOICE
BRANCHING (credited there to Garey and Johnson, unpublished; transformation from
3SAT).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching

/-- An instance: vertex count `n` (vertices `0, ..., n - 1`), arc list
`(tail, head, weight, class)`, `K`. -/
abbrev MultipleChoiceBranchingInstance := ℕ × List (ℕ × ℕ × ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: the arcs form a directed graph on `{0, ..., n - 1}` (no
self-loops, no arc listed twice), every weight is positive, and `0 < K`. -/
def WellFormed (i : MultipleChoiceBranchingInstance) : Prop :=
  (i.2.1.map fun a => (a.1, a.2.1)).Nodup ∧
    (∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2.1 < i.1 ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2.1) ∧ 0 < i.2.2

/-- A sublist `A'` of the arcs with total weight at least `K`, no two arcs entering the same
vertex, no directed cycle, and at most one arc from each class. -/
def MultipleChoiceBranchingFeasible (i : MultipleChoiceBranchingInstance) : Prop :=
  ∃ A' : List (ℕ × ℕ × ℕ × ℕ), A'.Sublist i.2.1 ∧
    i.2.2 ≤ (A'.map fun a => a.2.2.1).sum ∧
    (∀ a ∈ A', ∀ b ∈ A', a.2.1 = b.2.1 → a = b) ∧
    (∀ v, ¬ Relation.TransGen (fun x y => ∃ a ∈ A', a.1 = x ∧ a.2.1 = y) v v) ∧
    ∀ a ∈ A', ∀ b ∈ A', a.2.2.2 = b.2.2.2 → a = b

open Classical in
/-- MULTIPLE CHOICE BRANCHING as a decision problem over bitstrings. -/
noncomputable def multipleChoiceBranchingDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MultipleChoiceBranchingInstance) x with
  | some i => decide (WellFormed i ∧ MultipleChoiceBranchingFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching
