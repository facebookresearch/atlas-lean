/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDefs
public import CSLibExt.Complexity.NPComplete.DominatingSetK33FreeDefs

/-!
# Clique partition on graphs without a subdivision of K₃,₃

The instance and clique blocks are those of ordinary clique partition. The restriction
excludes six distinct branch vertices joined by nine paths meeting only at common endpoints.
The decision problem rejects malformed instances and undecodable bitstrings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK33Free

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
  (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free (HasK33Subdivision)

/-- Well-formedness of an instance: a well-formed PARTITION INTO CLIQUES instance (simple edge list,
`0 < K ≤ |V|`) whose graph has no subgraph homeomorphic to `K₃,₃`. -/
def WellFormed (i : PartitionIntoCliquesInstance) : Prop :=
  PartitionIntoCliques.WellFormed i ∧ ¬ HasK33Subdivision (Graph i)

open Classical in
/-- PARTITION INTO CLIQUES for K₃,₃-free graphs as a decision problem over bitstrings. -/
noncomputable def partitionIntoCliquesK33FreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PartitionIntoCliquesInstance) x with
  | some i => decide (WellFormed i ∧ PartitionIntoCliquesFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK33Free
