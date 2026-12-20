/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Henderson–Hasselbalch equation

One ionizable group exists in a protonated form `HA` and a deprotonated form `A⁻`. With ideal
activities, concentrations in M, acid dissociation constant `Ka > 0`, hydrogen-ion concentration
`h > 0`, `pH = -log₁₀ h` and `pKa = -log₁₀ Ka`, equilibrium means `h [A⁻] = Ka [HA]` and
`[HA] + [A⁻] = C > 0`. Then `pH = pKa + log₁₀ ([A⁻] / [HA])`, the deprotonated fraction
`α = [A⁻] / C` is `1 / (1 + 10 ^ (pKa - pH))`, and `α`, as a function of pH, increases strictly
from `0` to `1` and equals `1 / 2` exactly at `pH = pKa`. Here `log₁₀` is `Real.logb 10` and
`10 ^ x` is `Real.rpow`.

## Main results

* `henderson_hasselbalch`: the Henderson–Hasselbalch equation, the deprotonated and protonated
  fractions, and the monotonicity, limits and midpoint of the deprotonated fraction.

## References

* J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2, "Amino Acids and the
  Henderson–Hasselbalch Equation: Isoelectric Points".
* L. P. Kozlowski, "IPC – Isoelectric Point Calculator", *Biology Direct* 11 (2016), 55,
  Methods, Eqs. 1 and 2. https://doi.org/10.1186/s13062-016-0159-9
-/

open Filter Topology

namespace Domains.Biology.Biochemistry.HendersonHasselbalch

/-- **Henderson–Hasselbalch equation** (McMurry, Section 26.2; Kozlowski, Eqs. 1 and 2). Let
`HA ⇌ H⁺ + A⁻` be one acid–base pair with ideal activities, concentrations `HA = [HA]` and
`A = [A⁻]` in M, acid dissociation constant `Ka > 0`, hydrogen-ion concentration `h > 0`,
`pH = -log₁₀ h` and `pKa = -log₁₀ Ka`, at equilibrium: `h [A⁻] = Ka [HA]` and
`[HA] + [A⁻] = C > 0`. Then:

1. if `[HA] > 0` and `[A⁻] > 0`, then `pH = pKa + log₁₀ ([A⁻] / [HA])`;
2. the deprotonated fraction `α = [A⁻] / C` is `α(pH) = 1 / (1 + 10 ^ (pKa - pH))`, and
   `1 - α(pH) = 1 / (1 + 10 ^ (pH - pKa))`;
3. `α(p) = 1 / (1 + 10 ^ (pKa - p))` is strictly increasing in `p`, with `α(p) → 0` as
   `p → -∞` and `α(p) → 1` as `p → ∞`, and `α = 1 / 2`, that is `[HA] = [A⁻]`, if and only if
   `pH = pKa`.

Here `log₁₀` is `Real.logb 10` and `10 ^ x` is `Real.rpow`. -/
public theorem henderson_hasselbalch {Ka h HA A C pH pKa : ℝ} (hKa : 0 < Ka) (hh : 0 < h)
    (hpH : pH = -Real.logb 10 h) (hpKa : pKa = -Real.logb 10 Ka) (heq : h * A = Ka * HA)
    (hC : HA + A = C) (hC₀ : 0 < C) :
    (0 < HA → 0 < A → pH = pKa + Real.logb 10 (A / HA)) ∧
      A / C = 1 / (1 + (10 : ℝ) ^ (pKa - pH)) ∧
      1 - A / C = 1 / (1 + (10 : ℝ) ^ (pH - pKa)) ∧
      StrictMono (fun p : ℝ ↦ 1 / (1 + (10 : ℝ) ^ (pKa - p))) ∧
      Tendsto (fun p : ℝ ↦ 1 / (1 + (10 : ℝ) ^ (pKa - p))) atBot (𝓝 0) ∧
      Tendsto (fun p : ℝ ↦ 1 / (1 + (10 : ℝ) ^ (pKa - p))) atTop (𝓝 1) ∧
      (A / C = 1 / 2 ↔ pH = pKa) ∧ (HA = A ↔ pH = pKa) := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  -- Both forms are present: `[HA] (h + Ka) = h C > 0`, and `[A⁻] = (Ka / h) [HA]`.
  have hprod : HA * (h + Ka) = h * C := by
    rw [← hC]
    linear_combination -heq
  have hHA : 0 < HA := by
    by_contra hn
    have : HA * (h + Ka) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (by linarith)
    nlinarith [mul_pos hh hC₀]
  have hA : 0 < A := by
    have : 0 < h * A := heq ▸ mul_pos hKa hHA
    exact pos_of_mul_pos_right this hh.le
  -- The two powers of ten are the ratios `h / Ka` and `Ka / h`.
  have hdiff : pKa - pH = Real.logb 10 (h / Ka) := by
    rw [Real.logb_div hh.ne' hKa.ne', hpH, hpKa]; ring
  have hpow : (10 : ℝ) ^ (pKa - pH) = h / Ka := by
    rw [hdiff, Real.rpow_logb (by norm_num) (by norm_num) (div_pos hh hKa)]
  have hpow' : (10 : ℝ) ^ (pH - pKa) = Ka / h := by
    rw [show pH - pKa = -(pKa - pH) by ring, Real.rpow_neg (by norm_num), hpow, inv_div]
  have hfrac : A / C = 1 / (1 + (10 : ℝ) ^ (pKa - pH)) := by
    rw [hpow, ← hC]
    field_simp
    linear_combination heq
  have hkey : (10 : ℝ) ^ (pKa - pH) = 1 ↔ pH = pKa := by
    constructor
    · intro h1
      have := (Real.rpow_right_inj (x := (10 : ℝ)) (by norm_num) (by norm_num)).1
        (h1.trans (Real.rpow_zero 10).symm)
      linarith
    · intro h1
      rw [h1, sub_self, Real.rpow_zero]
  refine ⟨fun _ _ ↦ ?_, hfrac, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Item 1: `[A⁻] / [HA] = Ka / h`.
    have hratio : A / HA = Ka / h := by
      field_simp
      linear_combination heq
    rw [hratio, Real.logb_div hKa.ne' hh.ne', hpH, hpKa]
    ring
  · rw [hpow', ← hC]
    field_simp
    linear_combination -heq
  · intro p q hpq
    have hlt : (10 : ℝ) ^ (pKa - q) < (10 : ℝ) ^ (pKa - p) :=
      Real.rpow_lt_rpow_of_exponent_lt h10 (by linarith)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · have hexp : Tendsto (fun p : ℝ ↦ pKa - p) atBot atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_left _ pKa tendsto_neg_atBot_atTop
    have hden : Tendsto (fun p : ℝ ↦ 1 + (10 : ℝ) ^ (pKa - p)) atBot atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_rpow_atTop_of_base_gt_one 10 h10).comp hexp)
    exact hden.inv_tendsto_atTop.congr fun p ↦ (one_div _).symm
  · have hexp : Tendsto (fun p : ℝ ↦ pKa - p) atTop atBot := by
      simpa only [sub_eq_add_neg] using tendsto_atBot_add_const_left _ pKa tendsto_neg_atTop_atBot
    have hden : Tendsto (fun p : ℝ ↦ 1 + (10 : ℝ) ^ (pKa - p)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add ((tendsto_rpow_atBot_of_base_gt_one 10 h10).comp hexp)
    simpa [one_div] using hden.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  · -- Item 3, midpoint: `α = 1 / 2` exactly when `10 ^ (pKa - pH) = 1`.
    rw [hfrac, ← hkey]
    have hpos : 0 < 1 + (10 : ℝ) ^ (pKa - pH) := by positivity
    constructor
    · intro h2
      field_simp at h2
      linarith
    · intro h1
      rw [h1]
      norm_num
  · -- `[HA] = [A⁻]` exactly when `h = Ka`, that is `pH = pKa`.
    rw [← hkey, hpow, div_eq_one_iff_eq hKa.ne']
    constructor
    · intro hAA
      subst hAA
      exact mul_right_cancel₀ hA.ne' (by linarith)
    · intro hhK
      subst hhK
      exact (mul_left_cancel₀ hh.ne' heq).symm

end Domains.Biology.Biochemistry.HendersonHasselbalch
