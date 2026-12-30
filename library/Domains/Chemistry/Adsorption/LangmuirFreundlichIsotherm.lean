/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Adsorption.LangmuirIsotherm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field

/-!
# The Langmuir–Freundlich isotherm

The Langmuir–Freundlich loading at pressure `p ≥ 0` is `n(p) = a b p^c / (1 + b p^c)`
(`langmuirFreundlichLoading`), with maximal loading `a > 0`, affinity `b > 0` and heterogeneity
exponent `c > 0`. It is the Langmuir loading at the pressure `p^c`
(`langmuirFreundlichLoading_eq_langmuirLoading`), so for `c = 1` it is the Langmuir isotherm
(`langmuirFreundlichLoading_one`). It is strictly increasing on `p ≥ 0`
(`langmuirFreundlichLoading_strictMonoOn`) and tends to `a` as `p → ∞`
(`tendsto_langmuirFreundlichLoading_atTop`). Its slope at `0⁺`, the limit of `n(p) / p`, is
infinite for `c < 1` (`tendsto_langmuirFreundlichLoading_div_atTop`) and zero for `c > 1`
(`tendsto_langmuirFreundlichLoading_div_zero`), so it has a finite nonzero Henry constant exactly
when `c = 1` (`exists_tendsto_langmuirFreundlichLoading_div_iff`); for `c = 1` it is `a b`
(`tendsto_langmuirFreundlichLoading_div_one`). With `b' = b^{1/c}`, for `b ≥ 0`, `c ≠ 0` and
`p ≥ 0` the loading is `n(p) = a (b' p)^c / (1 + (b' p)^c)`
(`langmuirFreundlichLoading_eq_rpow_mul`).

## Main definitions

* `langmuirFreundlichLoading`: the Langmuir–Freundlich loading `a b p^c / (1 + b p^c)`.

## Main results

* `langmuirFreundlichLoading_one`: for `c = 1` it is the Langmuir loading.
* `langmuirFreundlichLoading_strictMonoOn`, `tendsto_langmuirFreundlichLoading_atTop`:
  strictly increasing on `[0, ∞)`, with limit `a` at infinity.
* `tendsto_langmuirFreundlichLoading_div_atTop`, `tendsto_langmuirFreundlichLoading_div_zero`:
  the slope at `0⁺` is infinite for `c < 1` and zero for `c > 1`.
* `exists_tendsto_langmuirFreundlichLoading_div_iff`: a finite nonzero Henry constant exists
  exactly when `c = 1`.
* `tendsto_langmuirFreundlichLoading_div_one`: for `c = 1` the Henry constant is `a b`.
* `langmuirFreundlichLoading_eq_rpow_mul`: the form with `(b^{1/c} p)^c`.

## Proof

All statements reduce to the Langmuir loading at `p^c` and to the behaviour of real powers:
`p ↦ p^c` is strictly increasing on `[0, ∞)` and tends to infinity, and
`n(p) / p = a b p^{c-1} / (1 + b p^c)` for `p > 0`, where `p^{c-1}` tends to infinity as
`p → 0⁺` for `c < 1` and to `0` for `c > 1`, while `1 + b p^c` tends to `1`.

## References

* A. Nuhnen and C. Janiak, *A practical guide to calculate the isosteric heat/enthalpy of
  adsorption via adsorption isotherms in metal–organic frameworks, MOFs*, Dalton Transactions 49
  (2020), 10295–10307, equation (4) and the remark on the form `(b p)^c` (not read; unverified).
* C. M. Simon, B. Smit and M. Haranczyk, *pyIAST documentation*, FAQ "Why don't you include the
  commonly-used Freundlich or Langmuir-Freundlich isotherms?" (not read; unverified).
-/

namespace Domains.Chemistry.Adsorption.LangmuirFreundlichIsotherm

open Filter Set Topology
open Domains.Chemistry.Adsorption.LangmuirIsotherm
  (langmuirCoverage langmuirLoading langmuirLoading_strictMonoOn tendsto_langmuirLoading_atTop
    hasDerivAt_langmuirLoading_zero langmuirLoading_zero)

@[expose] public section

/-- **Langmuir–Freundlich isotherm.** For pressure `p ≥ 0` the Langmuir–Freundlich loading is
`n(p) = a b p^c / (1 + b p^c)`, with maximal loading `a > 0`, affinity constant `b > 0` and
heterogeneity exponent `c > 0`. The formula is a total real function, with real powers and Lean's
division by zero; outside this regime it has no adsorption interpretation.

Source: A. Nuhnen and C. Janiak, *A practical guide to calculate the isosteric heat/enthalpy of
adsorption via adsorption isotherms in metal–organic frameworks, MOFs*, Dalton Transactions 49
(2020), 10295–10307 (equation (4)) (not read; unverified). -/
noncomputable def langmuirFreundlichLoading (a b c p : ℝ) : ℝ :=
  a * b * p ^ c / (1 + b * p ^ c)

end

/-- The Langmuir–Freundlich loading at `p` is the Langmuir loading at `p^c`. -/
public theorem langmuirFreundlichLoading_eq_langmuirLoading (a b c p : ℝ) :
    langmuirFreundlichLoading a b c p = langmuirLoading a b (p ^ c) := by
  simp only [langmuirFreundlichLoading, langmuirLoading, langmuirCoverage]
  ring

/-- **For `c = 1` the Langmuir–Freundlich isotherm is the Langmuir isotherm.** The identity
holds for all real `a`, `b` and `p`.

Source: A. Nuhnen and C. Janiak, *A practical guide to calculate the isosteric heat/enthalpy of
adsorption via adsorption isotherms in metal–organic frameworks, MOFs*, Dalton Transactions 49
(2020), 10295–10307 (equation (4)) (not read; unverified). -/
public theorem langmuirFreundlichLoading_one (a b p : ℝ) :
    langmuirFreundlichLoading a b 1 p = langmuirLoading a b p := by
  rw [langmuirFreundlichLoading_eq_langmuirLoading, Real.rpow_one]

/-- For `c > 0` the loading at zero pressure is zero. -/
public theorem langmuirFreundlichLoading_zero (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    langmuirFreundlichLoading a b c 0 = 0 := by
  simp [langmuirFreundlichLoading, Real.zero_rpow hc.ne']

/-- **The Langmuir–Freundlich loading is strictly increasing on `p ≥ 0`**, for `a, b, c > 0`.

Source: A. Nuhnen and C. Janiak, *A practical guide to calculate the isosteric heat/enthalpy of
adsorption via adsorption isotherms in metal–organic frameworks, MOFs*, Dalton Transactions 49
(2020), 10295–10307 (equation (4)) (not read; unverified). -/
public theorem langmuirFreundlichLoading_strictMonoOn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : StrictMonoOn (langmuirFreundlichLoading a b c) (Ici 0) := by
  intro x hx y hy hxy
  rw [langmuirFreundlichLoading_eq_langmuirLoading, langmuirFreundlichLoading_eq_langmuirLoading]
  exact langmuirLoading_strictMonoOn ha hb (Real.rpow_nonneg hx c) (Real.rpow_nonneg hy c)
    (Real.rpow_lt_rpow hx hxy hc)

/-- **The Langmuir–Freundlich loading tends to the maximal loading `a` as `p → ∞`**, for `b > 0`
and `c > 0` (any real `a`).

Source: A. Nuhnen and C. Janiak, *A practical guide to calculate the isosteric heat/enthalpy of
adsorption via adsorption isotherms in metal–organic frameworks, MOFs*, Dalton Transactions 49
(2020), 10295–10307 (equation (4)) (not read; unverified). -/
public theorem tendsto_langmuirFreundlichLoading_atTop (a : ℝ) {b c : ℝ} (hb : 0 < b)
    (hc : 0 < c) : Tendsto (langmuirFreundlichLoading a b c) atTop (𝓝 a) :=
  ((tendsto_langmuirLoading_atTop a hb).comp (tendsto_rpow_atTop hc)).congr fun p ↦
    (langmuirFreundlichLoading_eq_langmuirLoading a b c p).symm

/-- For `p > 0`, `n(p) / p = a b p^(c - 1) / (1 + b p^c)`. -/
private theorem langmuirFreundlichLoading_div {a b c p : ℝ} (hp : 0 < p) :
    langmuirFreundlichLoading a b c p / p = a * b * p ^ (c - 1) / (1 + b * p ^ c) := by
  rw [langmuirFreundlichLoading, Real.rpow_sub_one hp.ne']
  ring

/-- As `p → 0⁺`, `a b / (1 + b p^c)` tends to `a b` for `c > 0`. -/
private theorem tendsto_coefficient (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℝ ↦ a * b / (1 + b * p ^ c)) (𝓝[>] 0) (𝓝 (a * b)) := by
  have h := (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto
  rw [Real.zero_rpow hc.ne'] at h
  have hden : Tendsto (fun p : ℝ ↦ 1 + b * p ^ c) (𝓝 0) (𝓝 (1 + b * 0)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝 0) (𝓝 1)).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ b) (𝓝 0) (𝓝 b)).mul h)
  have h' : Tendsto (fun p : ℝ ↦ a * b / (1 + b * p ^ c)) (𝓝 0) (𝓝 (a * b / (1 + b * 0))) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ a * b) (𝓝 0) (𝓝 (a * b))).div hden (by simp)
  rw [mul_zero, add_zero, div_one] at h'
  exact h'.mono_left nhdsWithin_le_nhds

/-- **For `c < 1` the slope at `0⁺` is infinite.** For `a, b > 0` and `0 < c < 1`,
`n(p) / p → ∞` as `p → 0⁺`.

Source: A. Nuhnen and C. Janiak, *A practical guide to calculate the isosteric heat/enthalpy of
adsorption via adsorption isotherms in metal–organic frameworks, MOFs*, Dalton Transactions 49
(2020), 10295–10307 (equation (4)) (not read; unverified). -/
public theorem tendsto_langmuirFreundlichLoading_div_atTop {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hc1 : c < 1) :
    Tendsto (fun p ↦ langmuirFreundlichLoading a b c p / p) (𝓝[>] 0) atTop := by
  have hpow : Tendsto (fun p : ℝ ↦ p ^ (c - 1)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  refine (hpow.atTop_mul_pos (mul_pos ha hb) (tendsto_coefficient a b hc)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [langmuirFreundlichLoading_div hp]
  ring

/-- **For `c > 1` the slope at `0⁺` is zero.** For `c > 1`, `n(p) / p → 0` as `p → 0⁺`. The
limit holds for every real `a` and `b`, so the page's conditions `a, b > 0` are not needed.

Source: A. Nuhnen and C. Janiak, *A practical guide to calculate the isosteric heat/enthalpy of
adsorption via adsorption isotherms in metal–organic frameworks, MOFs*, Dalton Transactions 49
(2020), 10295–10307 (equation (4)) (not read; unverified). -/
public theorem tendsto_langmuirFreundlichLoading_div_zero (a b : ℝ) {c : ℝ} (hc1 : 1 < c) :
    Tendsto (fun p ↦ langmuirFreundlichLoading a b c p / p) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun p : ℝ ↦ p ^ (c - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (c - 1) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h := hpow.mul (tendsto_coefficient a b (by linarith : (0 : ℝ) < c))
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [langmuirFreundlichLoading_div hp]
  ring

/-- **For `c = 1` the Henry constant is `a b`.** For `c = 1`, `n(p) / p → a b` as `p → 0⁺`, for all
real `a` and `b`. Since the loading for `c = 1` is the Langmuir loading
(`langmuirFreundlichLoading_one`), this is the right-hand difference quotient of main's
`Domains.Chemistry.Adsorption.LangmuirIsotherm.hasDerivAt_langmuirLoading_zero`.

Source: A. Nuhnen and C. Janiak, *A practical guide to calculate the isosteric heat/enthalpy of
adsorption via adsorption isotherms in metal–organic frameworks, MOFs*, Dalton Transactions 49
(2020), 10295–10307 (equation (4)) (not read; unverified). -/
public theorem tendsto_langmuirFreundlichLoading_div_one (a b : ℝ) :
    Tendsto (fun p ↦ langmuirFreundlichLoading a b 1 p / p) (𝓝[>] 0) (𝓝 (a * b)) := by
  simpa only [langmuirFreundlichLoading_one, zero_add, langmuirLoading_zero,
    sub_zero, smul_eq_mul, inv_mul_eq_div] using
    (hasDerivAt_langmuirLoading_zero a b).tendsto_slope_zero_right

/-- **A finite nonzero Henry constant exactly when `c = 1`.** For `a, b, c > 0`, the slope
`n(p) / p` has a finite nonzero limit as `p → 0⁺` if and only if `c = 1`.

Source: A. Nuhnen and C. Janiak, *A practical guide to calculate the isosteric heat/enthalpy of
adsorption via adsorption isotherms in metal–organic frameworks, MOFs*, Dalton Transactions 49
(2020), 10295–10307 (equation (4)) (not read; unverified). -/
public theorem exists_tendsto_langmuirFreundlichLoading_div_iff {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) :
    (∃ K, K ≠ 0 ∧
      Tendsto (fun p ↦ langmuirFreundlichLoading a b c p / p) (𝓝[>] 0) (𝓝 K)) ↔ c = 1 := by
  constructor
  · rintro ⟨K, hK0, hK⟩
    rcases lt_trichotomy c 1 with h | h | h
    · exact absurd hK
        (not_tendsto_nhds_of_tendsto_atTop
          (tendsto_langmuirFreundlichLoading_div_atTop ha hb hc h) K)
    · exact h
    · exact absurd (tendsto_nhds_unique hK (tendsto_langmuirFreundlichLoading_div_zero a b h)) hK0
  · rintro rfl
    exact ⟨a * b, (mul_pos ha hb).ne', tendsto_langmuirFreundlichLoading_div_one a b⟩

/-- **The form with `(b' p)^c`.** For `b ≥ 0`, `c ≠ 0` and `p ≥ 0`, with `b' = b^(1/c)`,
`n(p) = a (b' p)^c / (1 + (b' p)^c)`; this covers the physical range `a, b, c > 0`, `p ≥ 0`.

Source: A. Nuhnen and C. Janiak, *A practical guide to calculate the isosteric heat/enthalpy of
adsorption via adsorption isotherms in metal–organic frameworks, MOFs*, Dalton Transactions 49
(2020), 10295–10307 (remark after equation (4) on the form `(b p)^c`) (not read; unverified). -/
public theorem langmuirFreundlichLoading_eq_rpow_mul (a : ℝ) {b c p : ℝ} (hb : 0 ≤ b) (hc : c ≠ 0)
    (hp : 0 ≤ p) :
    langmuirFreundlichLoading a b c p =
      a * (b ^ (1 / c) * p) ^ c / (1 + (b ^ (1 / c) * p) ^ c) := by
  have h : (b ^ (1 / c) * p) ^ c = b * p ^ c := by
    rw [Real.mul_rpow (Real.rpow_nonneg hb _) hp, ← Real.rpow_mul hb, one_div_mul_cancel hc,
      Real.rpow_one]
  rw [h, langmuirFreundlichLoading, mul_assoc]

end Domains.Chemistry.Adsorption.LangmuirFreundlichIsotherm
