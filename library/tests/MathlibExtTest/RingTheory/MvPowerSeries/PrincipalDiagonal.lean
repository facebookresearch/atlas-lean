/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MvPowerSeries.PrincipalDiagonal

/-! # Tests for the principal diagonal -/

open MvPowerSeries

variable {K : Type*} [Field K]

example {d : ℕ} (hd : 1 ≤ d) (H : MvPowerSeries (Fin d) K) :
    PowerSeries.coeff 0 (principalDiagonal hd H).1 = constantCoeff H := by
  rw [(principalDiagonal hd H).2, ← coeff_zero_eq_constantCoeff_apply]
  refine congrArg (fun k => coeff k H) ?_
  ext i
  simp

example (H : MvPowerSeries (Fin 1) K) (n : ℕ) :
    PowerSeries.coeff n (principalDiagonal le_rfl H).1 = coeff (Finsupp.single 0 n) H := by
  rw [(principalDiagonal le_rfl H).2]
  refine congrArg (fun k => coeff k H) ?_
  exact Finsupp.ext fun i => by simp [Fin.eq_zero i]
