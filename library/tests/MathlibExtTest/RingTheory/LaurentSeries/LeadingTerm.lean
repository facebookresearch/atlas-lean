/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.LaurentSeries.LeadingTerm

/-! The missing term and a pole over an arbitrary field. -/

open HahnSeries LaurentStart
open scoped LaurentSeries PowerSeries

variable {K : Type*} [Field K]

/-- The series type used here is a fraction field of the power series ring. -/
example : IsFractionRing K⟦X⟧ K⸨X⸩ := inferInstance

/-- There is no leading term for zero. -/
example : start (0 : K⸨X⸩) = none := (rules _).1.mpr rfl

/-- A monomial of order minus three retains both its exponent and its coefficient. -/
example (a : K) (ha : a ≠ 0) :
    start (single (-3 : ℤ) a) = some (-3, a, single (-3 : ℤ) a) := by
  simp [start, single_ne_zero ha, order_single ha]
