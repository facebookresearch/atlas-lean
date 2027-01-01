/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ArithmeticRootsCriticalGaps
import Mathlib.Tactic.Linarith

open Polynomial MathlibExt.Analysis.ArithmeticRootsCriticalGapsErdosProblem1114Wanted

example (a d x : ℝ) : ¬(apPolynomial a d 0).derivative.IsRoot x := by
  rw [apPolynomial.eq_def]
  simp [IsRoot.def]

example (a d x : ℝ) : (apPolynomial a d 1).derivative.IsRoot x ↔ x = a + d / 2 := by
  rw [apPolynomial.eq_def, Finset.prod_range_succ, derivative_mul, IsRoot.def]
  simp
  constructor <;> intro h <;> linarith

example (a d x y z : ℝ) (m : ℕ) (hd : 0 < d) (hxy : x < y) (hyz : y < z)
    (hx : (apPolynomial a d m).derivative.IsRoot x)
    (hy : (apPolynomial a d m).derivative.IsRoot y)
    (hz : (apPolynomial a d m).derivative.IsRoot z)
    (hn : ∀ w, (apPolynomial a d m).derivative.IsRoot w → w ≤ x ∨ w = y ∨ z ≤ w)
    (hc : (x + y) / 2 = a + m * d / 2) : y - x ≤ z - y :=
  (criticalGapsIncreaseOutward_holds a d m hd x y z hxy hyz hx hy hz hn).1 hc.ge
