/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.Theis.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Theis drawdown for a constant-rate well

The well-function formula solves the radial diffusion equation with three limiting conditions.

## i. Overview

A fully penetrating line well draws water from a uniform confined aquifer of infinite
horizontal extent. Let `T` denote transmissivity, `S` storativity and `Q` the pumping rate.
At positive radius `r` and time `t`, differentiating the well function at
`u = r² S / (4 T t)` gives the radial and time derivatives of the drawdown.

The two terms of the radial operator have cancelling inverse-square contributions.
At the well, multiplying the radial derivative by the circumference and transmissivity
leaves a finite limit. At large radius or small positive time, the argument of the well
function tends to infinity.

## ii. Key results

* `radial_flux` gives the signed flux at every positive radius and time.
* `drawdown_solves` proves smoothness, the radial equation, the initial and far-field
  conditions and the prescribed pumping limit.

## iii. Table of contents

* A. Smoothness and radial derivatives
* B. Time derivative and radial diffusion
* C. The three limiting conditions

## iv. References

* [C. V. Theis, *The relation between the lowering of the piezometric surface and the
  rate and duration of discharge of a well using ground-water storage*
  (USGS 1952 reprint, p. 3, (4), and p. 4, conditions following (5))][theis1935relation]
  gives the drawdown formula and physical assumptions. The differential equation
  and limits are verified here by direct calculation.
-/

namespace PhyslibExt.EarthScience.Theis

open Filter Set Topology
open scoped ContDiff

variable {T S r t : ℝ}

/-! ## A. Smoothness and radial derivatives -/

private lemma argument_pos (hT : 0 < T) (hS : 0 < S) (hr : 0 < r) (ht : 0 < t) :
    0 < theisVariable S T r t := by
  unfold theisVariable
  positivity

private lemma drawdown_smooth (Q : ℝ) (hT : 0 < T) (hS : 0 < S) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => theisDrawdown Q S T p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  intro p hp
  have hr : 0 < p.1 := hp.1
  have ht : 0 < p.2 := hp.2
  have hu : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => theisVariable S T z.1 z.2) p := by
    unfold theisVariable
    fun_prop (disch := positivity)
  have hc : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => Q / (4 * Real.pi * T)) p := contDiffAt_const
  have hw := (contDiffAt_wellFunction (argument_pos hT hS hr ht)).comp p hu
  exact (hc.mul hw).contDiffWithinAt

private lemma argument_radial (S T r t : ℝ) :
    HasDerivAt (fun ρ => theisVariable S T ρ t) (2 * r * S / (4 * T * t)) r := by
  simpa [theisVariable] using ((hasDerivAt_pow 2 r).mul_const S).div_const (4 * T * t)

private lemma radial_formula (Q : ℝ) (hT : 0 < T) (hS : 0 < S) (hr : 0 < r) (ht : 0 < t) :
    radialDeriv (theisDrawdown Q S T) r t =
      -Q / (2 * Real.pi * T) * Real.exp (-theisVariable S T r t) / r := by
  have hw := (hasDerivAt_wellFunction (argument_pos hT hS hr ht)).comp r
    (argument_radial S T r t)
  refine ((hw.const_mul (Q / (4 * Real.pi * T))).congr_deriv ?_).deriv
  unfold theisVariable
  field_simp
  ring

/-- For $T, S, r, t > 0$ and any real $Q$, the radial flux satisfies
$2\pi T r\,\partial_r s(r,t) = -Q\exp(-r^2 S/(4 T t))$. In particular it is negative
when the well is pumped at a positive rate. -/
public lemma radial_flux (Q : ℝ) (hT : 0 < T) (hS : 0 < S) (hr : 0 < r) (ht : 0 < t) :
    2 * Real.pi * T * r * radialDeriv (theisDrawdown Q S T) r t =
      -Q * Real.exp (-theisVariable S T r t) := by
  rw [radial_formula Q hT hS hr ht]
  field_simp

private lemma radial_second (Q : ℝ) (hT : 0 < T) (hS : 0 < S) (hr : 0 < r) (ht : 0 < t) :
    radialDeriv2 (theisDrawdown Q S T) r t =
      Q / (2 * Real.pi * T) * Real.exp (-theisVariable S T r t) *
        (S / (2 * T * t) + 1 / r ^ 2) := by
  have he : HasDerivAt (fun ρ => Real.exp (-theisVariable S T ρ t))
      (Real.exp (-theisVariable S T r t) * -(2 * r * S / (4 * T * t))) r :=
    (argument_radial S T r t).neg.exp
  have hd := (he.const_mul (-Q / (2 * Real.pi * T))).fun_div (hasDerivAt_id' r) hr.ne'
  have hloc : (fun ρ => radialDeriv (theisDrawdown Q S T) ρ t) =ᶠ[𝓝 r]
      (fun ρ => -Q / (2 * Real.pi * T) * Real.exp (-theisVariable S T ρ t) / ρ) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact radial_formula Q hT hS hρ ht
  refine ((hd.congr_of_eventuallyEq hloc).congr_deriv ?_).deriv
  field_simp
  ring

/-! ## B. Time derivative and radial diffusion -/

private lemma time_formula (Q : ℝ) (hT : 0 < T) (hS : 0 < S) (hr : 0 < r) (ht : 0 < t) :
    timeDeriv (theisDrawdown Q S T) r t =
      Q / (4 * Real.pi * T) * Real.exp (-theisVariable S T r t) / t := by
  have hd : HasDerivAt (fun τ => 4 * T * τ) (4 * T) t := by
    simpa using (hasDerivAt_id' t).const_mul (4 * T)
  have hu : HasDerivAt (theisVariable S T r) (-theisVariable S T r t / t) t := by
    refine ((hasDerivAt_const t (r ^ 2 * S)).fun_div hd (by dsimp; positivity)).congr_deriv ?_
    unfold theisVariable
    field_simp
    ring
  have hp := argument_pos hT hS hr ht
  have hw := (hasDerivAt_wellFunction hp).comp t hu
  refine ((hw.const_mul (Q / (4 * Real.pi * T))).congr_deriv ?_).deriv
  field_simp

private lemma drawdown_equation (Q : ℝ) (hT : 0 < T) (hS : 0 < S) :
    IsRadialAquiferSolution S T (theisDrawdown Q S T) := by
  intro r t hr ht
  rw [time_formula Q hT hS hr ht, radial_second Q hT hS hr ht, radial_formula Q hT hS hr ht]
  field_simp
  ring

/-! ## C. The three limiting conditions -/

/-- For $T,S,Q > 0$, the Theis drawdown is smooth on the open positive quadrant and
solves the radial confined-aquifer equation. The initial and far-field drawdowns vanish
as limits, and the signed flux approaches `-Q` at the well. The sign of `Q`
is unnecessary for these identities because the response is linear in `Q`.

Source: [C. V. Theis, *The relation between the lowering of the piezometric surface and
the rate and duration of discharge of a well using ground-water storage*
(USGS 1952 reprint, p. 3, (4), and p. 4, conditions following (5))][theis1935relation]
supplies the model. The smoothness, equation and limits follow by differentiation and
the decay of the well function. -/
public theorem drawdown_solves (T S Q : ℝ) (hT : 0 < T) (hS : 0 < S) (_hQ : 0 < Q) :
    let s := theisDrawdown Q S T
    ((∀ k : ℕ, ContDiffOn ℝ k (fun p : ℝ × ℝ => s p.1 p.2)
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) ∧
      IsRadialAquiferSolution S T s ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun t => s r t) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun r => s r t) atTop (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun r => 2 * Real.pi * T * r * radialDeriv s r t) (𝓝[>] 0) (𝓝 (-Q)))) := by
  intro s
  refine ⟨contDiffOn_infty.mp (drawdown_smooth Q hT hS), drawdown_equation Q hT hS, ?_, ?_, ?_⟩
  · intro r hr
    have hu : Tendsto (fun t => theisVariable S T r t) (𝓝[>] 0) atTop := by
      have hc : 0 < r ^ 2 * S / (4 * T) := by positivity
      simpa only [theisVariable, ← div_eq_mul_inv, div_div] using
        tendsto_inv_nhdsGT_zero.const_mul_atTop hc
    have hs := (tendsto_wellFunction_atTop.comp hu).const_mul (Q / (4 * Real.pi * T))
    rw [mul_zero] at hs
    exact hs
  · intro t ht
    have hu : Tendsto (fun r => theisVariable S T r t) atTop atTop :=
      ((tendsto_pow_atTop (α := ℝ) (show (2 : ℕ) ≠ 0 by decide)).atTop_mul_const hS).atTop_div_const
        (show 0 < 4 * T * t by positivity)
    have hs := (tendsto_wellFunction_atTop.comp hu).const_mul (Q / (4 * Real.pi * T))
    rw [mul_zero] at hs
    exact hs
  · intro t ht
    have hc : Continuous (fun r => -Q * Real.exp (-theisVariable S T r t)) := by
      unfold theisVariable
      fun_prop (disch := positivity)
    have hl : Tendsto (fun r => -Q * Real.exp (-theisVariable S T r t)) (𝓝 0) (𝓝 (-Q)) := by
      simpa [theisVariable] using hc.tendsto (0 : ℝ)
    refine (tendsto_nhdsWithin_of_tendsto_nhds hl).congr' ?_
    exact eventually_nhdsWithin_of_forall fun r hr => (radial_flux Q hT hS hr ht).symm

end PhyslibExt.EarthScience.Theis
