/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.QuantumMechanics.RadialCoulomb.LaguerreFactor
import Mathlib.Tactic.NormNum

/-!
# Tests for the Coulomb Laguerre factor

## i. Overview

Check the boundary `ℓ = n` and the coefficients of `L₂^(3)` at `n = 3`, `ℓ = 1`.
-/

open Polynomial RadialCoulomb

example (n : ℕ) : laguerreFactor n n le_rfl = 1 := by
  simp [laguerreFactor, PhyslibAlpha.laguerre, PhyslibAlpha.laguerreCoeff]

example : (laguerreFactor 3 1 (by decide)).coeff 0 = 10 := by
  rw [laguerreFactor_coeff_zero]
  norm_num [Nat.choose]

example : (laguerreFactor 3 1 (by decide)).coeff 1 = -5 ∧
    (laguerreFactor 3 1 (by decide)).coeff 2 = 1 / 2 := by
  norm_num [laguerreFactor, PhyslibAlpha.laguerre, PhyslibAlpha.laguerreCoeff,
    Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow, Nat.factorial, Nat.choose]
