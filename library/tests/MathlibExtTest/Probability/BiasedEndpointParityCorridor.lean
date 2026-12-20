/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BiasedEndpointParityCorridor
import Mathlib.Tactic

/-! # Endpoint disagreement ranges with pinned interior marginals

The survey model, its checks and the coupling criterion for a biased sequence of pair readings
are defined and proved here. -/

namespace BiasedEndpointParityCorridorTest
open MathlibExt.Probability.BiasedEndpointParityCorridor

example : let s : List (ℝ × ℝ) := [(3/4,1/2),(1/2,1/2),(1/2,1/2)]
    let t : List (ℝ × ℝ) := [(3/4,1/2),(2/3,1/2),(1/2,1/2)]
    fit (1/4) s (3/4) (1/2) ∧ fit (1/4) t (3/4) (1/2) := by
  intro s t
  apply (MathlibExt.Probability.BiasedEndpointParityCorridor.range (a := 1/4)
    (by norm_num [Set.mem_Ioo]) s t
    (by norm_num [s,sound,last,Set.mem_Icc]) (by norm_num [t,sound,last,Set.mem_Icc])
    rfl rfl (1/2)).2
  norm_num [s,corridor,last,Set.mem_Icc]

end BiasedEndpointParityCorridorTest
