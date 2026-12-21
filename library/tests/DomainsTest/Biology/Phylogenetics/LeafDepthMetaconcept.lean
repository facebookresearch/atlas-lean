/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.LeafDepthMetaconcept

/-!
# Tests for the first-order leaf depth metaconcept

* The metaconcept is the sum over the leaves of `f` at their depths.
* With `f = 0` it vanishes.
-/

namespace LeafDepthMetaconceptTest

open scoped NNReal
open WantedExt.Biology.LeafDepthMetaconceptWanted

example {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : V) (f : ℝ≥0 → ℝ) :
    leafDepthMetaconcept G r f = ∑ x ∈ G.leaves, f (leafDepth G r x : ℝ≥0) :=
  rfl

example {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : V) :
    leafDepthMetaconcept G r (fun _ => 0) = 0 := by
  simp [leafDepthMetaconcept]

end LeafDepthMetaconceptTest
