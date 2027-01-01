/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Knot.CyclicSeam
import Mathlib.Tactic

open TorusKnot Set Function
noncomputable section
namespace CyclicSeamTest

-- Deleting an arbitrary point of ordinary three-space leaves the actual map on π₁ bijective.
example (p : EuclideanSpace ℝ (Fin 3)) (x : ↥(({p} : Set _)ᶜ)) :
    Bijective (FundamentalGroup.map (ContinuousMap.subtypeVal ({p}ᶜ : Set _)) x) := by
  let f := Homeomorph.addRight p
  have ef : f 0 = p := zero_add p
  have : LocallyPathConnectedSpace ↥(({f 0} : Set _)ᶜ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  have h := (puncture_chart (ContinuousMap.ofClass f) f.isOpenEmbedding).2
  change ∀ x : ↥(({f 0} : Set _)ᶜ), Bijective (FundamentalGroup.map
    (ContinuousMap.subtypeVal _) x) at h
  rw [ef] at h; exact h x

end CyclicSeamTest
end
