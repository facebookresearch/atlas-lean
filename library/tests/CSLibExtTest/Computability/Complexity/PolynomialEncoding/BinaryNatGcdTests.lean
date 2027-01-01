/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd

/-! Regression tests for the polynomial-time greatest common divisor of binary natural
numbers. -/

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.BinaryNatGcd

-- Euclid steps: `(12, 8) → (8, 4) → (4, 0)`, then fixed.
example : gcdStep^[2] (12, 8) = (4, 0) := by decide
example : gcdStep^[5] (12, 8) = (4, 0) := by decide
-- Coprime inputs reach `(1, 0)`.
example : gcdStep^[5] (13, 8) = (1, 0) := by decide
-- A zero second component is fixed from the start.
example : gcdStep (7, 0) = (7, 0) := by decide

example : gcdStep^[2 * 4] (12, 8) = (Nat.gcd 12 8, 0) :=
  iterate_gcdStep_eq (k := 4) (by decide) (by decide) le_rfl

example : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := isPolyTime_natGcd
