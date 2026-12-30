/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.Kinetics.RateLaws
public import PhyslibExt.Engineering.Process.CSTR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.SteadyCableTransfer


/-!
# First-order conversion: plug flow versus a stirred tank

For an irreversible first-order reaction in a constant-density liquid, the plug-flow
outlet is the batch endpoint `Chemistry.Kinetics.firstOrderSol`, so its conversion is
`1 - exp (-k * τ)` against the stirred tank's `k * τ / (1 + k * τ)` at the same residence
time `τ = V_R / Q_f`. The former dominates the latter for every nonnegative Damköhler
number, with equality exactly at zero.

## i. Overview

The volume-coordinate balance makes `c v * exp (k * (v / Q_f))` have zero derivative within
`Set.Icc 0 V_R`, so it keeps its feed value; this gives the outlet identity. The Damköhler
inequality with its equality case follows from `x + 1 < exp x` for `x ≠ 0`. These are the
two private proof steps.

## ii. Key results

- `Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison`: the
  outlet identity, both conversion formulas, the Damköhler inequality with its equality
  case, and the resulting weak, if-and-only-if and strict comparisons.

## iii. References

- J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd edition, seventh printing (November 2026), §4.7, pp. 156–159, especially Example 4.8,
  p. 159. https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/.
-/

@[expose] public section

namespace Chemistry.FirstOrderConversionComparisonWanted

/-- For every nonnegative Damköhler number `d`, `d / (1 + d) ≤ 1 - exp (-d)`, with equality
exactly at `d = 0`: for `d ≠ 0` the inequality is strict, since `d + 1 < exp d`. -/
private lemma damkohler_conversion_le (d : ℝ) (hd : 0 ≤ d) :
    d / (1 + d) ≤ 1 - Real.exp (-d) ∧
      (1 - Real.exp (-d) = d / (1 + d) ↔ d = 0) := by
  by_cases h : d = 0
  · simp [h]
  suffices H : d / (1 + d) < 1 - Real.exp (-d) from ⟨H.le, iff_of_false H.ne' h⟩
  rw [Real.exp_neg]
  field_simp
  linarith [Real.add_one_lt_exp h]

/-- The plug-flow outlet is the batch endpoint: for `0 ≤ V_R`, under the volume-coordinate
balance `hc` with production law `fun a ↦ -k * a` and the feed condition `hc0`, `c V_R` equals
`Chemistry.Kinetics.firstOrderSol c_Af k (V_R / Q_f)`. By `hc`, `c v * exp (k * (v / Q_f))` has
zero derivative within `Set.Icc 0 V_R`, so it is constant there. -/
private lemma outlet_eq_firstOrderSol (k c_Af V_R Q_f : ℝ) (hV : 0 ≤ V_R) (c : ℝ → ℝ)
    (hc0 : c 0 = c_Af)
    (hc : ∀ v ∈ Set.Icc 0 V_R,
      HasDerivWithinAt c (Q_f⁻¹ • (-k * c v)) (Set.Icc 0 V_R) v) :
    c V_R = Chemistry.Kinetics.firstOrderSol c_Af k (V_R / Q_f) := by
  have h := MathlibExt.Biology.Biophysics.MembraneCable.eq_of_hasDerivWithinAt_zero
    (fun v hv ↦ ((hc v hv).mul
      (((hasDerivAt_id' v).div_const Q_f).const_mul k).exp.hasDerivWithinAt).congr_deriv
      (by simp only [smul_eq_mul, div_eq_mul_inv]; ring)) V_R ⟨hV, le_rfl⟩
  simpa [Chemistry.Kinetics.firstOrderSol, hc0, Real.exp_neg, ← div_eq_mul_inv,
    eq_div_iff (Real.exp_ne_zero _)] using h

/-- **First-order conversion: plug flow versus a stirred tank.** For an irreversible
first-order reaction in a constant-density liquid, let the rate constant be nonnegative,
the feed concentration, reactor volume and constant volumetric flow be positive, and
`τ = V_R / Q_f` be the common residence time. The hypothesis `hc` is the volume-coordinate
plug-flow balance from `Chemistry.PlugFlow.batch_in_residence_time`, with production law
`fun a ↦ -k * a`. The outlet is the endpoint of `Chemistry.Kinetics.firstOrderSol`, the
batch solution characterized by `Chemistry.Kinetics.firstOrderSol_unique`.

With conversion defined as `1 - c_A / c_Af` and the stirred-tank concentration given by
`Engineering.Process.CSTR.steady`, the conversions are `1 - exp (-k * τ)` and
`k * τ / (1 + k * τ)`. For every nonnegative Damköhler number, the former expression is
at least the latter, with equality exactly at zero. Thus plug flow has at least the
stirred tank's conversion at the same residence time, strictly more when `k * τ > 0`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, seventh printing (November 2026), §4.7, pp. 156–159, especially Example 4.8,
p. 159. https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/. -/
public theorem firstOrder_conversion_comparison
    (k c_Af V_R Q_f : ℝ) (hk : 0 ≤ k) (hfeed : 0 < c_Af)
    (hV : 0 < V_R) (hQ : 0 < Q_f) (c : ℝ → ℝ) (hc0 : c 0 = c_Af)
    (hc : ∀ v ∈ Set.Icc 0 V_R,
      HasDerivWithinAt c (Q_f⁻¹ • (-k * c v)) (Set.Icc 0 V_R) v) :
    let τ := V_R / Q_f
    let Da := k * τ
    let xPFR := 1 - c V_R / c_Af
    let xCSTR := 1 - Engineering.Process.CSTR.steady V_R Q_f k c_Af / c_Af
    c V_R = Chemistry.Kinetics.firstOrderSol c_Af k τ ∧
    xPFR = 1 - Real.exp (-Da) ∧
    xCSTR = Da / (1 + Da) ∧
    (∀ d : ℝ, 0 ≤ d →
      d / (1 + d) ≤ 1 - Real.exp (-d) ∧
      (1 - Real.exp (-d) = d / (1 + d) ↔ d = 0)) ∧
    xCSTR ≤ xPFR ∧
    (xPFR = xCSTR ↔ Da = 0) ∧
    (0 < Da → xCSTR < xPFR) := by
  intro τ Da xPFR xCSTR
  have hQf : Q_f ≠ 0 := ne_of_gt hQ
  have hAf : c_Af ≠ 0 := ne_of_gt hfeed
  have hτpos : 0 < τ := div_pos hV hQ
  have hDa0 : 0 ≤ Da := mul_nonneg hk hτpos.le
  have hsol : c V_R = Chemistry.Kinetics.firstOrderSol c_Af k τ :=
    outlet_eq_firstOrderSol k c_Af V_R Q_f hV.le c hc0 hc
  have hP : xPFR = 1 - Real.exp (-Da) := by
    change 1 - c V_R / c_Af = 1 - Real.exp (-(k * (V_R / Q_f)))
    have hdiv : c V_R / c_Af = Real.exp (-(k * (V_R / Q_f))) := by
      rw [hsol]
      change c_Af * Real.exp (-k * (V_R / Q_f)) / c_Af = Real.exp (-(k * (V_R / Q_f)))
      rw [mul_div_cancel_left₀ _ hAf, neg_mul]
    rw [hdiv]
  have hC : xCSTR = Da / (1 + Da) := by
    change 1 - Engineering.Process.CSTR.steady V_R Q_f k c_Af / c_Af =
      (k * (V_R / Q_f)) / (1 + k * (V_R / Q_f))
    have hQkV : Q_f + k * V_R ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le hQ (le_add_of_nonneg_right (mul_nonneg hk hV.le)))
    have hD1 : (1:ℝ) + k * (V_R / Q_f) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one
        (le_add_of_nonneg_right (mul_nonneg hk (div_pos hV hQ).le)))
    change 1 - (Q_f * c_Af / (Q_f + k * V_R)) / c_Af =
      (k * (V_R / Q_f)) / (1 + k * (V_R / Q_f))
    field_simp
    ring
  obtain ⟨hle, heq⟩ := damkohler_conversion_le Da hDa0
  refine ⟨hsol, hP, hC, damkohler_conversion_le, ?_, ?_, ?_⟩
  · rw [hC, hP]
    exact hle
  · rw [hP, hC]
    exact heq
  · intro hpos
    rw [hC, hP]
    exact lt_of_le_of_ne hle (fun h => hpos.ne' (heq.mp h.symm))

end Chemistry.FirstOrderConversionComparisonWanted
