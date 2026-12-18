/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.AverageLeafBias

open MathlibExt.Computability.CommunicationComplexity

open Convexity

-- At depth zero a single transcript suffices even for a nonconstant target and arbitrary inputs.
example {X Y : Type*} [Fintype X] [Fintype Y] (μ : StdSimplex ℝ (X × Y))
    (f : X → Y → Bool) (b : Bool) : ∃ (L : Finset (List Bool)) (R : List Bool → Rectangle X Y),
    L.card ≤ 1 ∧ ∀ z : X × Y, ∃! t : L, z ∈ (R t.val).points := by
  let P : RandomizedProtocol X Y := StdSimplex.single (Protocol.output b)
  obtain ⟨L, R, hc, hp, _⟩ := exists_partition_average_bias μ P f le_rfl
  exact ⟨L, R, by simpa [P, RandomizedProtocol.cost, Protocol.depth] using hc, hp⟩
