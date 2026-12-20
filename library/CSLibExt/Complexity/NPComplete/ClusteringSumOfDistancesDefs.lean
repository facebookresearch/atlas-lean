/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClusteringDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Feasibility for the sum-of-distances variants of CLUSTERING

Both the general and the metric variant bound one sum over all ordered pairs in the
same block. Each pair of distinct elements of one block contributes both distances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDistances

open MetaMathlibExt.Complexity.NPComplete.Clustering (ClusteringInstance)

/-- Some surjective assignment `c` of the `n` elements to `K` parts makes the sum, over the
parts `Xⱼ = {x : c x = j}`, of `Σ_{x, y ∈ Xⱼ} d(x, y)` at most `B`. -/
def ClusteringSumOfDistancesFeasible (i : ClusteringInstance) : Prop :=
  ∃ c : Fin i.1.length → Fin i.2.1, Function.Surjective c ∧
    ∑ j : Fin i.2.1, ∑ x ∈ Finset.univ.filter (fun x => c x = j),
      ∑ y ∈ Finset.univ.filter (fun y => c y = j), Clustering.distance i x y ≤ i.2.2

end MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDistances
