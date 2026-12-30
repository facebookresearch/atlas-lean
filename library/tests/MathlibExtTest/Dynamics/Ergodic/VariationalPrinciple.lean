/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.VariationalPrinciple

import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy (ksEntropy)
open MathlibExt.Dynamics.Ergodic.VariationalPrinciple

namespace MathlibExtTest.Dynamics.Ergodic.VariationalPrinciple

-- On a compact metrizable space, a continuous map all of whose invariant probability measures have
-- entropy zero has nonpositive topological entropy.
example {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {T : Z → Z} (hT : Continuous T)
    (h : ∀ (μ : Measure Z) [IsProbabilityMeasure μ], MeasurePreserving T μ μ → ksEntropy μ T = 0) :
    Dynamics.topologicalEntropy T ≤ 0 := by
  by_contra hpos
  obtain ⟨μ, _, hμ, hent⟩ := exists_measure_of_topologicalEntropy_pos hT (not_le.1 hpos)
  exact hent.ne' (h μ hμ)

end MathlibExtTest.Dynamics.Ergodic.VariationalPrinciple
