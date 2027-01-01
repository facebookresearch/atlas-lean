/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OneSidedCrossingMinimizationMemNP

/-!
# BIPARTITE CROSSING NUMBER: definitions

The two layers may both be reordered. Unlike ONE-SIDED CROSSING MINIMIZATION, this problem
allows parallel edges: each copy participates separately in the crossing count. These definitions
are shared by the membership proof `BipartiteCrossingNumberMemNP` and the reduction from SAT
`BipartiteCrossingNumberSatDecPolyManyOneRedBipartiteCrossingNumber`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber

open OneSidedCrossingMinimization (crossings)

/-- An instance: the vertices of `V₁`, the vertices of `V₂`, the edges `(u, w)` (repetitions
allowed), and the bound `K`. -/
abbrev BipartiteCrossingNumberInstance := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: `V₁` and `V₂` are listed without repetition, and every edge
joins a vertex of `V₁` to a vertex of `V₂`. -/
def WellFormed (i : BipartiteCrossingNumberInstance) : Prop :=
  i.1.Nodup ∧ i.2.1.Nodup ∧ ∀ e ∈ i.2.2.1, e.1 ∈ i.1 ∧ e.2 ∈ i.2.1

/-- Some order of `V₁` and some order of `V₂` give a two-sided drawing with at most `K`
crossings. -/
def BipartiteCrossingNumberFeasible (i : BipartiteCrossingNumberInstance) : Prop :=
  ∃ order₁ order₂ : List ℕ, order₁.Perm i.1 ∧ order₂.Perm i.2.1 ∧
    crossings order₁ order₂ i.2.2.1 ≤ i.2.2.2

open Classical in
/-- BIPARTITE CROSSING NUMBER as a decision problem over bitstrings. -/
noncomputable def bipartiteCrossingNumberDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BipartiteCrossingNumberInstance) x with
  | some i => decide (WellFormed i ∧ BipartiteCrossingNumberFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber
