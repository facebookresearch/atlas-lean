/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.ShiftedLegendreSquare
import Mathlib.Tactic.Ring

open Polynomial

example : shiftedLegendre 0 ^ 2 = 1 := by
  rw [shiftedLegendre_sq]
  simp [coeff_shiftedLegendre]

example : shiftedLegendre 2 ^ 2 = 1 - 12 * (X * (1 - X)) + 36 * (X * (1 - X)) ^ 2 := by
  rw [shiftedLegendre_sq]
  simp [Finset.sum_range_succ, coeff_shiftedLegendre, Nat.centralBinom, Nat.choose]
  ring
