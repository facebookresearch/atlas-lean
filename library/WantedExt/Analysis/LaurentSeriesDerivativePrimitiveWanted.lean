/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import MathlibExt.Analysis.Complex.NormalConvergence
public import MathlibExt.Analysis.Series.RiemannRearrangement
public import MathlibExt.Analysis.SpecificLimits.GeometricTail

@[expose] public section

namespace WantedExt.Analysis.LaurentSeriesDerivativePrimitiveWanted

open Filter Topology
open scoped ENNReal

-- Compact uniform convergence with independent Laurent tails (internal helper).
private def HasLaurentSumOnCompactSubsets (u : ℤ → ℂ → ℂ) (g : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ gneg gpos : ℂ → ℂ,
    (∀ K : Set ℂ, IsCompact K → K ⊆ S →
      TendstoUniformlyOn
        (fun N z => ∑ k ∈ Finset.range N, u (-((k : ℤ) + 1)) z) gneg atTop K ∧
      TendstoUniformlyOn
        (fun N z => ∑ k ∈ Finset.range N, u (k : ℤ) z) gpos atTop K) ∧
    ∀ z ∈ S, g z = gneg z + gpos z

/-- **The derivative and a primitive of a Laurent series on an annulus.** Fix
$p\in\mathbb C$ and $0\le r_1<r_2\le\infty$, and set
$A=\{z:r_1<|z-p|<r_2\}$. Suppose $f(z)=\sum_{n\in\mathbb Z}c_n(z-p)^n$ on $A$, with
complex coefficients and uniform convergence on every compact subset of $A$, summing the
negative and nonnegative tails independently. Then $f$ is holomorphic on $A$ and
$$f'(z)=\sum_{n\in\mathbb Z}n c_n(z-p)^{n-1}.$$
This derivative series converges uniformly on every compact subset of $A$.
If $c_{-1}=0$, then
$$F(z)=\sum_{n\in\mathbb Z\setminus\{-1\}}\frac{c_n}{n+1}(z-p)^{n+1}$$
converges uniformly on every compact subset of $A$, defines a holomorphic function on all
of $A$, and satisfies $F'=f$ there. Both displayed series use the same independent tails;
the omitted term of the primitive is represented by zero. The condition $r_1<r_2$ is the source's
setting; the specification does not use it.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*,
[v1.10 (November 5, 2026)](https://www.jirka.org/ca/ca.pdf#page=107),
§4.4, Proposition 4.4.3(i)–(ii), pp. 107–108; annulus and summation convention, pp. 103–104. -/
theorem_wanted laurent_series_derivative_and_primitive
    (p : ℂ) (r₁ : ℝ) (r₂ : ℝ≥0∞) (c : ℤ → ℂ) (f : ℂ → ℂ)
    (hr₁ : 0 ≤ r₁) (_hr : ENNReal.ofReal r₁ < r₂)
    (hf : HasLaurentSumOnCompactSubsets (fun n z => c n * (z - p) ^ n) f
      {z : ℂ | r₁ < ‖z - p‖ ∧ ENNReal.ofReal ‖z - p‖ < r₂}) :
    let A := {z : ℂ | r₁ < ‖z - p‖ ∧ ENNReal.ofReal ‖z - p‖ < r₂}
    DifferentiableOn ℂ f A ∧
    (∃ g : ℂ → ℂ,
      HasLaurentSumOnCompactSubsets (fun n z => (n : ℂ) * c n * (z - p) ^ (n - 1)) g A ∧
      ∀ z ∈ A, HasDerivAt f (g z) z) ∧
    (c (-1) = 0 → ∃ F : ℂ → ℂ,
      HasLaurentSumOnCompactSubsets
        (fun n z => if n = -1 then 0 else c n / ((n : ℂ) + 1) * (z - p) ^ (n + 1)) F A ∧
      DifferentiableOn ℂ F A ∧ ∀ z ∈ A, HasDerivAt F (f z) z)

end WantedExt.Analysis.LaurentSeriesDerivativePrimitiveWanted
