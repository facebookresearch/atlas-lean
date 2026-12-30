/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Bounds for the interpolation polynomial -/

open Finset Polynomial
open scoped Real

namespace Complex

/-- **Bounds for the interpolation polynomial.** Let $S \ge 1$ be a natural number and let
$P = \prod_{1-S \le j \le S-1}(X-j) \in \mathbb{Z}[X]$, with $j$ ranging over integers. The claim
attributed to Gaudron and Rémond gives four properties of $P$:

1. The evaluations at $S$ and $-S$ are $(2S-1)!$ and $-(2S-1)!$, respectively.
2. For real $t$ with $|t| \le S$, the lower bound on $|P(t)|$ is
   $(S-1)!^2 |\sin(\pi t)|/\pi$.
3. For complex $z$ with $\min(|z|, 2|z-1|, 2|z+1|) \le 1$, the upper bound on $|P(z)|$ is
   $(S-1)!^2 \sinh(\pi)/\pi$.
4. For every integer $k$ and real $\rho \ge 0$, the least value of $|P|$ on the complex circle
   of center $k$ and radius $\rho$ is $\min(|P(k+\rho)|, |P(k-\rho)|)$.

Source: [É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*
(arXiv:1105.1230v1, Lemme 5.2, p. 15)][gaudron2014periodes] (not read; unverified). -/
theorem_wanted interpolation_polynomial_bounds {S : ℕ} (hS : 1 ≤ S) {P : ℤ[X]}
    (hP : P = ∏ j ∈ Ioo (-(S : ℤ)) S, (X - C j)) :
    (P.eval (S : ℤ) = ((2 * S - 1).factorial : ℤ) ∧
      P.eval (-(S : ℤ)) = -((2 * S - 1).factorial : ℤ)) ∧
    (∀ t : ℝ, |t| ≤ S → ((S - 1).factorial : ℝ) ^ 2 * π⁻¹ * |Real.sin (π * t)| ≤ |aeval t P|) ∧
    (∀ z : ℂ, min ‖z‖ (min (2 * ‖z - 1‖) (2 * ‖z + 1‖)) ≤ 1 →
      ‖aeval z P‖ ≤ ((S - 1).factorial : ℝ) ^ 2 * π⁻¹ * Real.sinh π) ∧
    (∀ (k : ℤ) (ρ : ℝ), 0 ≤ ρ →
      IsLeast ((fun z : ℂ ↦ ‖aeval z P‖) '' Metric.sphere (k : ℂ) ρ)
        (min ‖aeval ((k : ℂ) + (ρ : ℂ)) P‖ ‖aeval ((k : ℂ) - (ρ : ℂ)) P‖))

end Complex
