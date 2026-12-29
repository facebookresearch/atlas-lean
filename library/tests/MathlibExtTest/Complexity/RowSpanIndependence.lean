/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RowSpanIndependence

open MathlibExt.Complexity.SmallBias Finset
open scoped BigOperators

open Matrix

-- A zero column means the corresponding output bit is fixed, violating one-wise independence.
open scoped Classical in
example (H : Matrix (Fin 2) (Fin 3) (ZMod 2)) (j : Fin 3) (hj : H.col j = 0) :
    ¬∀ S : Finset (Fin 3), S.Nonempty → S.card ≤ 1 →
      (𝔼 z : LinearMap.range H.vecMulLinear,
        if (∑ i ∈ S, z.val i) = 0 then (1 : ℝ) else -1) = 0 := by
  intro h
  have q := (rowSpan_uniform_parity_iff H).mp h {j} (singleton_nonempty _) (by simp)
  simp [hj] at q
