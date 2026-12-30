/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.CatchmentWaterBalance
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Order.Monotone.Basic

/-!
# Linear-reservoir operating envelope

## i. Overview

The linear reservoir in `PhyslibExt.EarthScience.CatchmentWaterBalance` has
the same explicit profile as the one-compartment amount in
`MathlibExt.Analysis.ODE.ConstantInputRelaxation`, with recession
coefficient `k`, constant inflow `I`, initial storage `S0`, and steady
storage `I / k`. This companion module records that bridge and transports
the compartment envelope facts to storage: nonnegativity in the decay
regime, the two steady-storage bounds, and the supplied-capacity form.
`Smax` is an operating envelope, not a controller. No new reservoir
profile, empirical validation, or control law is introduced.

## ii. Key results

- `EarthScience.linearReservoirStorage_eq_amount`: the reservoir profile
  equals the compartment amount for `k ≠ 0`.
- `EarthScience.linearReservoirStorage_nonneg`: nonnegative data give
  nonnegative storage at nonnegative times.
- `EarthScience.linearReservoirStorage_le_steady` and
  `EarthScience.steady_le_linearReservoirStorage`: the profile stays on
  the initial side of the steady storage.
- `EarthScience.linearReservoirStorage_le_capacity`: storage remains in
  a supplied envelope containing both `S0` and `I / k`.

## iii. Table of contents

- A. Compartment-amount bridge
- B. Transported envelope results

## iv. References

- `PhyslibExt.EarthScience.CatchmentWaterBalance` for the reservoir
  profile and its water budget.
- `MathlibExt.Analysis.ODE.ConstantInputRelaxation` for the compartment
  amount, steady amount, and envelope facts.
-/

@[expose] public section

namespace EarthScience

/-! ## A. Compartment-amount bridge -/

/-- The linear-reservoir storage profile is the one-compartment amount with elimination rate `k`,
constant input `I`, and initial amount `S0`, whenever `k ≠ 0`. The compartment argument order is
`amount k I S0 t`. For `k = 0` the two differ when `I * t ≠ 0`: the storage is `S0`, by the
convention `x / 0 = 0`, while the amount is `S0 + I * t`. -/
theorem linearReservoirStorage_eq_amount {I k : ℝ} (hk : k ≠ 0)
    (S0 t : ℝ) :
    linearReservoirStorage I k S0 t
      = MathlibExt.Biology.Biophysics.CompartmentKinetics.amount k I S0 t := by
  rw [MathlibExt.Biology.Biophysics.CompartmentKinetics.amount_eq_of_ne_zero hk]
  rfl

/-! ## B. Transported envelope results -/

open MathlibExt.Biology.Biophysics.CompartmentKinetics

/-- Nonnegative inflow and initial storage give nonnegative
storage at every nonnegative time in the decay regime. -/
theorem linearReservoirStorage_nonneg {I k S0 t : ℝ}
    (hk : 0 < k) (hI : 0 ≤ I) (hS0 : 0 ≤ S0) (ht : 0 ≤ t) :
    0 ≤ linearReservoirStorage I k S0 t := by
  rw [linearReservoirStorage_eq_amount hk.ne']
  exact amount_nonneg hk.le hI hS0 ht

/-- For `k > 0`, starting at or below the steady storage `I / k`, the
profile never exceeds that steady storage. -/
theorem linearReservoirStorage_le_steady {I k S0 t : ℝ}
    (hk : 0 < k) (h : S0 ≤ I / k) :
    linearReservoirStorage I k S0 t ≤ I / k := by
  rw [linearReservoirStorage_eq_amount hk.ne']
  exact amount_le_steadyAmount hk h t

/-- For `k > 0`, starting at or above the steady storage `I / k`, the
profile never falls below that steady storage. -/
theorem steady_le_linearReservoirStorage {I k S0 t : ℝ}
    (hk : 0 < k) (h : I / k ≤ S0) :
    I / k ≤ linearReservoirStorage I k S0 t := by
  rw [linearReservoirStorage_eq_amount hk.ne']
  exact steadyAmount_le_amount hk h t

/-- Operating-envelope capacity form: for `k > 0` and at nonnegative times, if
both the initial storage and the steady storage are at most
`Smax`, then the storage remains at most `Smax`. The bound
`Smax` is a supplied envelope, not a controller. -/
theorem linearReservoirStorage_le_capacity {I k S0 Smax t : ℝ}
    (hk : 0 < k) (ht : 0 ≤ t) (hS0 : S0 ≤ Smax)
    (hsteady : I / k ≤ Smax) :
    linearReservoirStorage I k S0 t ≤ Smax := by
  rcases le_total S0 (I / k) with h | h
  · exact (linearReservoirStorage_le_steady hk h).trans hsteady
  · rw [linearReservoirStorage_eq_amount hk.ne']
    calc
      _ ≤ amount k I S0 0 := amount_antitone hk h ht
      _ = S0 := amount_zero k I S0
      _ ≤ Smax := hS0

end EarthScience
