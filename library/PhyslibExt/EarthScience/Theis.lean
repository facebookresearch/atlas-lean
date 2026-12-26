/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.Theis.Drawdown
public import PhyslibExt.EarthScience.Theis.Series
public import PhyslibExt.EarthScience.Theis.Uniqueness

/-!
# Theis drawdown in a confined aquifer

A constant-rate line well gives a radial diffusion problem on positive radius and time.

## i. Overview

The similarity variable is the squared radius divided by four times the hydraulic
diffusivity and the elapsed time. The well function solves the resulting equation.
The pumping limit fixes its multiplicative constant, and decay at infinity fixes
the additive constant. The uniqueness claim is restricted to similarity profiles.

## ii. Key results

- `theis_confined_aquifer_similarity_solution` combines smoothness, the radial equation,
  the initial and boundary conditions, similarity uniqueness and the convergent series.
  The logarithmic approximation uses the exact Euler–Mascheroni constant.

## iii. Table of contents

- A. Solution and approximation

## iv. References

- [C. V. Theis, *The relation between the lowering of the piezometric surface and the
  rate and duration of discharge of a well using ground-water storage*
  (USGS 1952 reprint, pp. 3–4, (3)–(5))][theis1935relation]
- [H. H. Cooper, Jr. and C. E. Jacob, *A generalized graphical method for evaluating
  formation constants and summarizing well-field history*
  (1946, p. 527, (1)–(2))][cooper1946generalized]
-/

open Filter Set Topology PhyslibExt.EarthScience.Theis

namespace WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted

/-! ## A. Solution and approximation -/

/-- **Theis's nonequilibrium confined-aquifer similarity solution.**
Let $T, S, Q > 0$. Let $W(u) = \int_u^\infty e^{-y}/y\,dy$, $u(r, t) = r^2 S/(4Tt)$ and
$s(r, t) = \frac{Q}{4\pi T} W(u(r, t))$. Say that a function $\tilde s(r, t)$ solves the radial
equation if $S\,\partial_t \tilde s = T(\partial_r^2 \tilde s + \frac{1}{r}\partial_r \tilde s)$ at
every $r > 0$ and $t > 0$. Then:
1. $s$ is $C^k$ on $\{(r, t) : r > 0,\ t > 0\}$ for every $k \in \mathbb{N}$ and solves the radial
   equation; $s(r, t) \to 0$ as $t \to 0^+$ for every $r > 0$; $s(r, t) \to 0$ as $r \to \infty$ for
   every $t > 0$; and $2\pi T r\,\partial_r s(r, t) \to -Q$ as $r \to 0^+$ for every $t > 0$.
   Moreover, if $F : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $(0, \infty)$, $F(v) \to 0$ as
   $v \to \infty$, $(r, t) \mapsto F(u(r, t))$ solves the radial equation, and
   $2\pi T r\,\partial_r F(u(r, t)) \to -Q$ as $r \to 0^+$ for every $t > 0$, then
   $F(v) = \frac{Q}{4\pi T} W(v)$ for every $v > 0$.
2. For every $u > 0$ the series $\sum_{k \ge 1} (-u)^k/(k\,k!)$ converges to
   $-\gamma - \ln u - W(u)$, where $\gamma$ is the Euler–Mascheroni constant. There is a constant
   $C$ such that $|W(u) - (-\gamma - \ln u)| \le C u$ for every $0 < u \le 1$.

Source: [C. V. Theis, *The relation between the lowering of the piezometric surface
and the rate and duration of discharge of a well using ground-water storage*
(USGS 1952 reprint, pp. 3–4, (3)–(5))][theis1935relation] for the series and drawdown,
and [H. H. Cooper, Jr. and C. E. Jacob, *A generalized graphical method for evaluating
formation constants and summarizing well-field history*
(1946, p. 527, (1)–(2))][cooper1946generalized] for the small-argument approximation.
The regularity, radial equation, limits, uniqueness and error bound with the exact
Euler constant are derived here. -/
public theorem theis_confined_aquifer_similarity_solution
    (T S Q : ℝ) (hT : 0 < T) (hS : 0 < S) (hQ : 0 < Q) :
    let s := theisDrawdown Q S T
    ((∀ k : ℕ, ContDiffOn ℝ k (fun p : ℝ × ℝ => s p.1 p.2)
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) ∧
      IsRadialAquiferSolution S T s ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun t => s r t) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun r => s r t) atTop (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun r => 2 * Real.pi * T * r * radialDeriv s r t) (𝓝[>] 0) (𝓝 (-Q)))) ∧
    (∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Ioi 0) → Tendsto F atTop (𝓝 0) →
      IsRadialAquiferSolution S T (fun r t => F (theisVariable S T r t)) →
      (∀ t : ℝ, 0 < t →
        Tendsto (fun r => 2 * Real.pi * T * r *
            radialDeriv (fun r' t' => F (theisVariable S T r' t')) r t)
          (𝓝[>] 0) (𝓝 (-Q))) →
      ∀ u : ℝ, 0 < u → F u = Q / (4 * Real.pi * T) * wellFunction u) ∧
    (∀ u : ℝ, 0 < u →
      HasSum (fun k : ℕ => (-u) ^ (k + 1) / ((k + 1 : ℝ) * ((k + 1).factorial : ℝ)))
        (-Real.eulerMascheroniConstant - Real.log u - wellFunction u)) ∧
    (∃ C : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 →
      |wellFunction u - (-Real.eulerMascheroniConstant - Real.log u)| ≤ C * u) := by
  exact ⟨drawdown_solves T S Q hT hS hQ, similarity_unique T S Q hT hS hQ,
    wellFunction_expansion⟩

end WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted
