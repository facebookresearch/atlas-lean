/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import MathlibExt.Analysis.SpecialFunctions.ModifiedBesselFirstKind

/-!
# Modified Bessel functions of nonnegative real order

On the positive half-line the real-order series agrees with `modifiedBesselI` at every
natural order.
-/

@[expose] public section

open scoped NNReal

namespace MetaMathlibExt

/-- The modified Bessel function of the first kind of nonnegative real order $ν$ at $x > 0$.
The prefactor $(x/2)^ν$ uses the real power.

Source: [F. W. J. Olver and L. C. Maximon, *Bessel Functions* (NIST DLMF, ch. 10, version 1.2.9
(2026-12-15), §10.25(ii), (10.25.2))][olverMaximonDLMF102026v129] (not read; unverified) -/
noncomputable def modifiedBesselIReal (ν : ℝ≥0) (x : Set.Ioi (0 : ℝ)) : ℝ :=
  ((x : ℝ) / 2) ^ (ν : ℝ) * ∑' k : ℕ,
    ((x : ℝ) ^ 2 / 4) ^ k / (k.factorial * Real.Gamma (k + (ν : ℝ) + 1))

/-- At every natural order and positive argument, the real-order function equals
the integer-order function `modifiedBesselI`. -/
theorem modifiedBesselIReal_natCast (m : ℕ) (x : Set.Ioi (0 : ℝ)) :
    modifiedBesselIReal m x = modifiedBesselI m x := by
  rw [modifiedBesselIReal, NNReal.coe_natCast, Real.rpow_natCast, ← tsum_mul_left, modifiedBesselI]
  apply tsum_congr
  intro k
  rw [modifiedBesselI_term, ← Nat.cast_add, Real.Gamma_nat_eq_factorial, div_pow, div_pow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, pow_add, pow_add]
  ring

end MetaMathlibExt
