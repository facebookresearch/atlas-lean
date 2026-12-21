/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BandwidthMemNP
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# BANDWIDTH for caterpillars with hairs of length at most 3: definitions

These definitions are used by
`WantedExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThreeWanted` and
`CSLibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThreeMemNP`.

Encoding: an instance `(n, E, K)` is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`; undecodable bitstrings and malformed instances are
no-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : Bandwidth.BandwidthInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

open Classical in
/-- `G` is a caterpillar with hairs of length at most `h`: a tree with a path `body` (a list of
distinct vertices, consecutive ones adjacent) such that every vertex off the body has degree at
most `2` and is within distance `h` of some body vertex. -/
def IsCaterpillarWithHairLength (h : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.IsTree ∧ ∃ body : List (Fin n), body.Nodup ∧ body.IsChain G.Adj ∧
    ∀ v, v ∉ body → G.degree v ≤ 2 ∧ ∃ b ∈ body, G.dist v b ≤ h

/-- Well-formedness of an instance: the parent's (a simple edge list on `Fin n`), the graph is a
caterpillar with hairs of length at most `3`, and `0 < K ≤ n`. -/
def WellFormed (i : Bandwidth.BandwidthInstance) : Prop :=
  Bandwidth.WellFormed i ∧ IsCaterpillarWithHairLength 3 (Graph i) ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- BANDWIDTH for caterpillars with hairs of length at most 3 as a decision problem over
bitstrings. -/
noncomputable def bandwidthCaterpillarsHairLengthThreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := Bandwidth.BandwidthInstance) x with
  | some i => decide (WellFormed i ∧ Bandwidth.BandwidthFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree
