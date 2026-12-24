/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionIsZeckendorfCollectionPeriodic

/-! # Tests for predecessors in periodic Zeckendorf collections -/

open MetaMathlibExt Finsupp

-- The first carry has just one digit to fill and need not be binary.
example : IsImmediatePredecessor (periodicZeckendorfCollection [3, 0])
    (single 1 1) (single 0 3) := by
  simpa [periodicTheta, Finset.sum_range_succ] using
    (isZeckendorfCollection_periodic [3, 0] (by decide) (by decide)).2 1 le_rfl

-- In the Fibonacci case, the predecessor fills both sides of a forced zero.
example : IsImmediatePredecessor (periodicZeckendorfCollection [1, 0])
    (single 3 1) (single 0 1 + single 2 1) := by
  rw [← periodicTheta_one_zero_three]
  exact (isZeckendorfCollection_periodic [1, 0] (by decide) (by decide)).2 3 (by decide)

-- At the lowest position, the basis digit itself is admissible even when it saturates its bound.
example : single 0 1 ∈ periodicZeckendorfCollection [1, 0] :=
  (isZeckendorfCollection_periodic [1, 0] (by decide) (by decide)).1.2.1 0
