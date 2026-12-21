/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Kinetics.ButlerVolmer

/-!
# Linear response of the Butler–Volmer current

For positive exchange current density, transfer coefficients, Faraday constant, gas constant,
and absolute temperature, with a natural electron count at least one, the equilibrium derivative
determines the positive charge-transfer resistance. Order-two exponential remainder bounds
give the two-sided quadratic error in the linear response.
The resistance simplifies when the transfer coefficients sum to one.

## References

M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare,
Spring 2014, Lecture 13, §3A (linearized Butler–Volmer current and activation resistance).
[Lecture notes](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec13.pdf),
[course](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/).
-/

namespace Domains.Chemistry

open Asymptotics Filter Topology Domains.Chemistry.Kinetics.ButlerVolmer

private lemma exp_linear_remainder (a : ℝ) :
    (fun x : ℝ => Real.exp (a * x) - (1 + a * x)) =O[𝓝 0]
      (fun x : ℝ => x ^ 2) := by
  have ht : Tendsto (fun x : ℝ => a * x) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => a * x) 0 := by fun_prop
    simpa only [mul_zero] using hc.tendsto
  have h := (Real.exp_sub_sum_range_isBigO_pow 2).comp_tendsto ht
  have h' : (fun x : ℝ => Real.exp (a * x) - (1 + a * x)) =O[𝓝 0]
      (fun x : ℝ => a ^ 2 * x ^ 2) := by
    simpa [Function.comp_def, Finset.sum_range_succ, mul_pow] using h
  exact h'.of_const_mul_right

/-- At fixed surface composition, let `j₀ > 0` be the exchange current density, let
`αₐ, α_c > 0` be the anodic and cathodic transfer coefficients, let the electron count
`n : ℕ` satisfy `n ≥ 1`, and let the absolute temperature `T > 0`. The Faraday constant
`F` and gas constant `R` are explicitly assumed positive. Put `f = F / (R * T)` and let
`j` be the oxidation-positive Butler–Volmer net current density as a function of overpotential.

The area-specific charge-transfer resistance `R_ct = R * T / (n * F * j₀ * (αₐ + α_c))`
is positive, and `j'(0) = j₀ * n * f * (αₐ + α_c) = 1 / R_ct`. Moreover,
`j(η) = η / R_ct + O(η ^ 2)` as `η → 0` from either side. If `αₐ + α_c = 1`, then
`R_ct = R * T / (n * F * j₀)`. With SI-valued parameters, `R_ct` has units `Ω m²`;
the statement uses real numerical values rather than a type of physical quantities.

Source: M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare,
Spring 2014, Lecture 13, §3A (linearized Butler–Volmer current and activation resistance).
[Lecture notes](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec13.pdf),
[course](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/).
Bazant treats total current with complementary coefficients `αₐ = 1 − α` and `α_c = α`.
The source does not prove the independent-coefficient current-density statement or its
two-sided `O(η²)` remainder in this form. -/
public theorem butlerVolmer_linear_response {j₀ αₐ α_c F R T : ℝ} {n : ℕ}
    (hj : 0 < j₀) (ha : 0 < αₐ) (hc : 0 < α_c) (hn : 1 ≤ n)
    (hF : 0 < F) (hR : 0 < R) (hT : 0 < T) :
    let f : ℝ := F / (R * T)
    let j : ℝ → ℝ := netCurrentDensity j₀ αₐ α_c (n : ℝ) f
    let R_ct : ℝ := R * T / ((n : ℝ) * F * j₀ * (αₐ + α_c))
    deriv j 0 = j₀ * (n : ℝ) * f * (αₐ + α_c) ∧
    j₀ * (n : ℝ) * f * (αₐ + α_c) = 1 / R_ct ∧
    0 < R_ct ∧
    ((fun η : ℝ => j η - η / R_ct) =O[𝓝 0] (fun η : ℝ => η ^ 2)) ∧
    (αₐ + α_c = 1 → R_ct = R * T / ((n : ℝ) * F * j₀))
    := by
  dsimp only
  let f : ℝ := F / (R * T)
  let R_ct : ℝ := R * T / ((n : ℝ) * F * j₀ * (αₐ + α_c))
  have hnNat : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnNat
  have hRT : 0 < R * T := mul_pos hR hT
  have hd : 0 < (n : ℝ) * F * j₀ * (αₐ + α_c) := by positivity
  have hs : j₀ * (n : ℝ) * f * (αₐ + α_c) = 1 / R_ct := by
    dsimp [f, R_ct]
    field_simp
  refine ⟨?_, hs, div_pos hRT hd, ?_, ?_⟩
  · rw [deriv_netCurrentDensity_zero]
    ring
  · have h := ((exp_linear_remainder (αₐ * (n : ℝ) * f)).sub
      (exp_linear_remainder (-(α_c * (n : ℝ) * f)))).const_mul_left j₀
    convert h using 1
    ext η
    change netCurrentDensity j₀ αₐ α_c (n : ℝ) f η - η / R_ct = _
    rw [div_eq_mul_inv η R_ct, ← one_div R_ct, ← hs]
    simp only [netCurrentDensity, neg_mul]
    ring
  · intro hsum
    rw [hsum, mul_one]

end Domains.Chemistry
