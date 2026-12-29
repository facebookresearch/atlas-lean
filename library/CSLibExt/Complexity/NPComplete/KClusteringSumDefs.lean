/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClusteringSumOfDistancesDefs

/-!
# K-CLUSTERING SUM: definitions

K-CLUSTERING SUM restricts the sum-of-distances variant of CLUSTERING to metrics. It
keeps the same partition into nonempty blocks and counts ordered pairs.

The problem and its sources are described in `WantedExt.Complexity.NPComplete.KClusteringSumWanted`.
The matrix entries, number of blocks and bound are binary naturals. The decision problem rejects
inputs that fail to decode or decode to malformed instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KClusteringSum

/-- Well-formedness of an instance: the parent's conditions (`Clustering.WellFormed`), distance
`0` exactly on the diagonal, and the triangle inequality `d(x, z) ≤ d(x, y) + d(y, z)` for all
elements `x, y, z`. -/
def WellFormed (i : Clustering.ClusteringInstance) : Prop :=
  Clustering.WellFormed i ∧
    (∀ x < i.1.length, ∀ y < i.1.length, Clustering.distance i x y = 0 ↔ x = y) ∧
    ∀ x < i.1.length, ∀ y < i.1.length, ∀ z < i.1.length,
      Clustering.distance i x z ≤ Clustering.distance i x y + Clustering.distance i y z

open Classical in
/-- K-CLUSTERING SUM as a decision problem over bitstrings. -/
noncomputable def kClusteringSumDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := Clustering.ClusteringInstance) x with
  | some i => decide (WellFormed i ∧
      ClusteringSumOfDistances.ClusteringSumOfDistancesFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.KClusteringSum
