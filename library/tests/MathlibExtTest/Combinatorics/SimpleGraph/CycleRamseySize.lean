/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CycleRamseySize

open Filter SimpleGraph MathlibExt.Combinatorics.ErdosProblem570Wanted

example : conjecture := conjecture_holds

example : ∀ᶠ (m : ℕ) in atTop,
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) → H.edgeSet.ncard = m →
        graphPairRamsey (cycleGraph 3) H ≤ 2 * m + 1 :=
  conjecture_holds 3 le_rfl

example : ∀ᶠ (m : ℕ) in atTop,
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) → H.edgeSet.ncard = m →
        graphPairRamsey (cycleGraph 6) H ≤ 2 * m + 2 :=
  conjecture_holds 6 (by decide)
