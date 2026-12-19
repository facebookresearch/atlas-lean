/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedThresholdThreeXor

open MathlibExt.Complexity.ThreeXor Finset
open scoped BigOperators

example {V : Type*} (l : List ((Fin 3 ↪ V) × Bool)) {k : ℕ} (hk : k ≤ l.length) :
    (thresholdPadding l k 1 1).length ≤ 9 * l.length ∧
      ((∃ v : V → Bool, k ≤ l.countP (threeXorHolds v)) ↔ ∃ w : V ⊕ Fin 3 → Bool,
        2 * (thresholdPadding l k 1 1).length ≤
          3 * (thresholdPadding l k 1 1).countP (threeXorHolds w)) :=
  fixed_threshold_three_xor l k 1 1 hk (by decide) (by decide)
