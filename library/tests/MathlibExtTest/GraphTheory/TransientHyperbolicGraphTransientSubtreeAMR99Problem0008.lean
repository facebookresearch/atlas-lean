/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.TransientHyperbolicGraphTransientSubtreeAMR99Problem0008

namespace MathlibExtTest.GraphTheory.TransientHyperbolicGraphTransientSubtreeAMR99Problem0008

open MathlibExt.GraphTheory.TransientHyperbolicGraphTransientSubtreeAMR99Problem0008Wanted

example : ∃ (V : Type) (G : SimpleGraph V), G.Connected ∧ HasBoundedDegree G ∧
    IsGromovHyperbolic G ∧ IsTransient G ∧
    ∀ H : G.Subgraph, H.coe.IsTree → ¬ IsTransient H.coe := by
  classical
  by_contra h
  apply transientHyperbolicHasTransientSubtree_refuted
  intro V G hc hd hh hr
  by_contra ht
  exact h ⟨V, G, hc, hd, hh, hr, fun H hH hR ↦ ht ⟨H, hH, hR⟩⟩

end MathlibExtTest.GraphTheory.TransientHyperbolicGraphTransientSubtreeAMR99Problem0008
