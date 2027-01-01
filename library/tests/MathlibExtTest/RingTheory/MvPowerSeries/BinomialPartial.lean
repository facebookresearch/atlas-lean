/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPowerSeries.Derivative
import MathlibExt.RingTheory.MvPowerSeries.BinomialPartial

open BinomialPartial MvPowerSeries

-- At order one this agrees with the ordinary formal partial derivative in the second variable.
example {K : Type*} [Field K] (P : MvPowerSeries (Fin 2) K) : partialY 1 P = pderiv 1 P := by
  apply MvPowerSeries.ext
  intro d
  have h : pair (d 0) (d 1 + 1) = d + Finsupp.single 1 1 := by
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
    exact ⟨by simp [pair], by simp [pair]⟩
  rw [coeff_pderiv]
  change (d 1 + 1).choose 1 • coeff (pair (d 0) (d 1 + 1)) P = _
  rw [h, Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]

-- In characteristic two the order-two binomial derivative keeps the X³ term of X³Y².
example : coeff (pair 3 0) (partialY 2 (monomial (pair 3 2) (1 : ZMod 2))) = 1 := by
  rw [(rules _ 2).2.1 3 0, zero_add, Nat.choose_self, one_smul, coeff_monomial_same]
