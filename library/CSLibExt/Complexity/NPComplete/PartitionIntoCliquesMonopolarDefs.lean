/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ClusterDeletionDefs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDefs

/-! # PARTITION INTO CLIQUES on monopolar graphs: definitions -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph WellFormed
  PartitionIntoCliquesFeasible)

/-- A graph is monopolar: its vertex set splits into a stable set `A` and its complement `B`
such that every connected component of `G[B]` is complete. -/
def IsMonopolar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ A : Set V, G.IsIndepSet A ∧ ClusterDeletion.IsClusterGraph (G.induce Aᶜ)

/-- Well-formedness of an instance: a well-formed PARTITION INTO CLIQUES instance whose graph is
monopolar. -/
def MonopolarWellFormed (i : PartitionIntoCliquesInstance) : Prop :=
  WellFormed i ∧ IsMonopolar (Graph i)

open Classical in
/-- PARTITION INTO CLIQUES on monopolar graphs as a decision problem over bitstrings. -/
noncomputable def partitionIntoCliquesMonopolarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := PartitionIntoCliquesInstance) x with
  | some i => decide (MonopolarWellFormed i ∧ PartitionIntoCliquesFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar
