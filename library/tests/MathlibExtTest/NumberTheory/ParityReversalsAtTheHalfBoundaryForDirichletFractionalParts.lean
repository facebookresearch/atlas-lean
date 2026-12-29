/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ParityReversalsAtTheHalfBoundaryForDirichletFractionalParts

import Mathlib

open Finset MetaMathlibExt

example :
    let c (w : Bool) (n : ℕ) := ∑ k ∈ Icc 1 n,
      if (if w then decide (2 * (n % k) ≤ k) else decide (2 * (n % k) < k)) then
        (if k % 2 = 0 then (1 : ℤ) else -1) else 0
    c false 1786 = -23 := by
  let h := parity_reversals_at_the_half_boundary_for_dirichlet_fractional_parts.2.2.2
  exact ((h 1786 (by decide) (by decide) (by decide)).2.2.2.2.1).mpr rfl
