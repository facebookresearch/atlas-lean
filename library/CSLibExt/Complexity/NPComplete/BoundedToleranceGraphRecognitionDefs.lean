/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ToleranceGraphRecognitionToleranceGraphRecognitionMemNP
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# BOUNDED TOLERANCE GRAPH RECOGNITION: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.BoundedToleranceGraphRecognitionWanted` use, moved here so that
their proofs can import them.

INSTANCE: a graph `G = (V, E)`. QUESTION: is `G` a bounded tolerance graph, that is, does it have a
tolerance representation in which every tolerance is at most the length of its vertex's interval?

The instance, the graph, the well-formedness condition and the tolerance representation are those
of TOLERANCE GRAPH RECOGNITION (`ToleranceGraphRecognition.IsToleranceRepresentation`).
Undecodable bitstrings, and bitstrings decoding to malformed instances, are no-instances.

Source:
G. B. Mertzios, I. Sau and S. Zaks, *The recognition of tolerance and bounded tolerance graphs*,
SIAM Journal on Computing 40 (2011), 1234-1257, doi:10.1137/090780328, Section 1
(not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedToleranceGraphRecognition

open MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition
  (ToleranceGraphRecognitionInstance Graph IsToleranceRepresentation)

/-- The graph of the instance is a bounded tolerance graph: it has a tolerance representation
in which every tolerance is at most the length of its vertex's interval. -/
def BoundedToleranceGraphRecognitionFeasible (i : ToleranceGraphRecognitionInstance) : Prop :=
  ∃ l r t : Fin i.1 → ℝ, IsToleranceRepresentation (Graph i) l r t ∧ ∀ v, t v ≤ r v - l v

open Classical in
/-- BOUNDED TOLERANCE GRAPH RECOGNITION as a decision problem over bitstrings. -/
noncomputable def boundedToleranceGraphRecognitionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ToleranceGraphRecognitionInstance) x with
  | some i =>
    decide (ToleranceGraphRecognition.WellFormed i ∧ BoundedToleranceGraphRecognitionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.BoundedToleranceGraphRecognition
