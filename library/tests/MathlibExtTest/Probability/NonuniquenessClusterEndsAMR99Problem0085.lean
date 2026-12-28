/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NonuniquenessClusterEndsAMR99Problem0085

open MeasureTheory MathlibExt.Probability.ProductBondPercolation
open MathlibExt.Probability.NonuniquenessClusterEndsAMR99Problem0085Wanted

namespace MathlibExtTest.Probability.NonuniquenessClusterEndsAMR99Problem0085

-- No infinite cluster can have a countable set of ends in this phase.
example (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V) (hc : G.Connected)
    (hl : ∀ v, (G.neighborSet v).Finite) (ht : IsQuasiTransitive G)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : criticalProb G < p)
    (hu : p < bondUniquenessThreshold G) :
    ∀ᵐ w ∂(gbernoulliLaw (V := V) p hp0 hp1), ∀ x : V,
      Countable (clusterEnds G w x) → (gcluster G w x).Finite := by
  filter_upwards [nonuniquenessClusterEnds_holds V G inferInstance hc hl ht p hp0 hp1 hp hu]
    with w hw x count
  by_contra infinite
  have le := Cardinal.mk_le_aleph0_iff.mpr count
  rw [hw x infinite] at le
  exact Cardinal.aleph0_lt_continuum.not_ge le

end MathlibExtTest.Probability.NonuniquenessClusterEndsAMR99Problem0085
