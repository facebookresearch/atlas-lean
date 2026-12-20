/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Domains.Biology.Biophysics.CompartmentKinetics.Absorption.Model

/-!
# Oral absorption budget

The administered-depot budget over the shared absorption model:
total amount change splits into the absorption loss `(1 - F)`
and central elimination, in derivative and integrated forms,
for distinct rates, equal rates, and the canonical amount.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral

namespace MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Budget

open MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model

/-- If a central amount `c` has derivative `F * ka * Ag - k * c` at `s`, then the total amount
`Ag + c` has derivative `-(1 - F) * ka * Ag - k * c` at `s`. -/
private theorem hasDerivAt_depot_add {F D ka k s : ℝ} {c : ℝ → ℝ}
    (hc : HasDerivAt c (F * ka * depotAmount D ka s - k * c s) s) :
    HasDerivAt (fun t => depotAmount D ka t + c t)
      (-(1 - F) * ka * depotAmount D ka s - k * c s) s := by
  convert (depot_hasDerivAt D ka s).add hc using 1
  ring

/-- Derivative of the distinct-rate total amount. -/
theorem hasDerivAt_totalAmount {F D ka k s : ℝ} (h : ka ≠ k) :
    HasDerivAt (fun t => depotAmount D ka t + centralAmount F D ka k t)
      (-(1 - F) * ka * depotAmount D ka s - k * centralAmount F D ka k s) s :=
  hasDerivAt_depot_add (central_hasDerivAt_distinct h)

/-- **Budget derivative.** At distinct rates `ka ≠ k`, the total amount derivative is the absorption
loss `-(1 - F) * ka * Ag` plus central elimination `-k * Ac`. -/
theorem budget_deriv {F D ka k t : ℝ} (h : ka ≠ k) :
    deriv (fun t => depotAmount D ka t + centralAmount F D ka k t) t =
      -(1 - F) * ka * depotAmount D ka t - k * centralAmount F D ka k t :=
  (hasDerivAt_totalAmount h).deriv

/-- If a central amount `c` has derivative `F * ka * Ag - k * c` at every time, then the integral
of `-(1 - F) * ka * Ag - k * c` over `[0, t]` is the change in the total amount `Ag + c`. -/
private theorem integral_eq_sub_of_hasDerivAt_central {F D ka k t : ℝ} {c : ℝ → ℝ}
    (hc : ∀ s, HasDerivAt c (F * ka * depotAmount D ka s - k * c s) s) :
    (∫ s in (0:ℝ)..t, (-(1 - F) * ka * depotAmount D ka s - k * c s)) =
      (depotAmount D ka t + c t) - (depotAmount D ka 0 + c 0) := by
  have hAg : Continuous (depotAmount D ka) :=
    continuous_iff_continuousAt.2 fun s => (depot_hasDerivAt D ka s).continuousAt
  have hAc : Continuous c := continuous_iff_continuousAt.2 fun s => (hc s).continuousAt
  have hcont : Continuous (fun s => -(1 - F) * ka * depotAmount D ka s - k * c s) :=
    (continuous_const.mul hAg).sub (continuous_const.mul hAc)
  exact integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_depot_add (hc s))
    (hcont.intervalIntegrable _ _)

/-- **Integrated budget.** At distinct rates `ka ≠ k`, the change in total amount over `[0, t]`
equals the integral of the two loss terms (an oriented integral for `t < 0`). -/
theorem budget_integral {F D ka k t : ℝ} (h : ka ≠ k) :
    (∫ s in (0:ℝ)..t, (-(1 - F) * ka * depotAmount D ka s -
      k * centralAmount F D ka k s)) =
      (depotAmount D ka t + centralAmount F D ka k t) -
        (depotAmount D ka 0 + centralAmount F D ka k 0) :=
  integral_eq_sub_of_hasDerivAt_central fun _ => central_hasDerivAt_distinct h

/-- **Full bioavailability bookkeeping.** At `F = 1` the
absorption-loss term vanishes from the budget derivative. -/
theorem budget_deriv_full {D ka k t : ℝ} (h : ka ≠ k) :
    deriv (fun t => depotAmount D ka t + centralAmount 1 D ka k t) t =
      -k * centralAmount 1 D ka k t := by
  have h1 := @budget_deriv 1 D ka k t h
  rw [h1]
  ring

/-- Derivative of the equal-rate total amount. -/
theorem hasDerivAt_totalAmountEqual {F D ka s : ℝ} :
    HasDerivAt (fun t => depotAmount D ka t + centralAmountEqual F D ka t)
      (-(1 - F) * ka * depotAmount D ka s - ka * centralAmountEqual F D ka s) s :=
  hasDerivAt_depot_add central_hasDerivAt_equal

/-- **Equal-rate budget derivative.** -/
theorem budget_deriv_equal {F D ka t : ℝ} :
    deriv (fun t => depotAmount D ka t + centralAmountEqual F D ka t) t =
      -(1 - F) * ka * depotAmount D ka t - ka * centralAmountEqual F D ka t :=
  hasDerivAt_totalAmountEqual.deriv

/-- **Equal-rate integrated budget.** -/
theorem budget_integral_equal {F D ka t : ℝ} :
    (∫ s in (0:ℝ)..t, (-(1 - F) * ka * depotAmount D ka s -
      ka * centralAmountEqual F D ka s)) =
      (depotAmount D ka t + centralAmountEqual F D ka t) -
        (depotAmount D ka 0 + centralAmountEqual F D ka 0) :=
  integral_eq_sub_of_hasDerivAt_central fun _ => central_hasDerivAt_equal

/-- **Canonical budget derivative.** Against the canonical
central amount the budget holds at all rates. -/
theorem budget_deriv_canonical {F D ka k t : ℝ} :
    deriv (fun t => depotAmount D ka t + centralAmountCanonical F D ka k t) t =
      -(1 - F) * ka * depotAmount D ka t - k * centralAmountCanonical F D ka k t :=
  (hasDerivAt_depot_add (hasDerivAt_centralAmountCanonical F D ka k t)).deriv

/-- **Canonical integrated budget.** -/
theorem budget_integral_canonical {F D ka k t : ℝ} :
    (∫ s in (0:ℝ)..t, (-(1 - F) * ka * depotAmount D ka s -
      k * centralAmountCanonical F D ka k s)) =
      (depotAmount D ka t + centralAmountCanonical F D ka k t) -
        (depotAmount D ka 0 + centralAmountCanonical F D ka k 0) :=
  integral_eq_sub_of_hasDerivAt_central (hasDerivAt_centralAmountCanonical F D ka k)

end MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Budget
