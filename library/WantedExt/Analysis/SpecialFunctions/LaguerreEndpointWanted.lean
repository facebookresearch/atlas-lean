/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.ConfluentHypergeometric
public import MathlibExt.Analysis.SpecialFunctions.GeneralizedHypergeometric
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The second solution at the singular endpoint of the Laguerre equation: wanted result

A target statement about the confluent hypergeometric equation `r u'' + (k + 1 - r) u' + λ u = 0`
on `r > 0`, for a natural number `k` and a complex number `λ`: Kummer's function `M(-λ, k + 1, ·)`
is an entire solution with value `1` at `0`, every solution that is not a multiple of it behaves
like a nonzero multiple of `log r` (for `k = 0`) or of `r⁻ᵏ` (for `k ≥ 1`) as `r → 0⁺`, and the
solutions that are square integrable near `0` for the measure `rᵏ e⁻ʳ dr` are all of them for
`k = 0` and exactly the multiples of `M(-λ, k + 1, ·)` for `k ≥ 1`.

## Conventions

* `λ` is `lam : ℂ`; `P = M(-λ, k + 1, ·)` is `generalizedHypergeometricValue {-lam} {k + 1}`.
* For real `λ` the statement records `P r = confluentHypergeometric (-λ) (k + 1) r` at real `r`.
* A solution is `IsSolution u`: `u : ℝ → ℂ` twice differentiable at each `r > 0`, solving there.
* Independent of `P` is `¬ IsMultipleOfP u`; `∼` as `r → 0⁺` is `IsEquivalent` along `𝓝[>] 0`.
* `SqIntegrableNearZero u`: on some `(0, ε)`, `u` is a.e. an `Lp ℂ 2` element for `rᵏ e⁻ʳ dr`.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics*
  (§10.4, Problem 10.10, p. 271) (not read; unverified)][teschl2014mathematical]
-/

@[expose] public section

namespace MathlibExt.Analysis.SpecialFunctions.LaguerreEndpointWanted

open Asymptotics Filter MeasureTheory Topology

/-- **The second solution at the singular endpoint of the Laguerre equation.** For an integer
$k \ge 0$ and a spectral parameter $\lambda \in \mathbb{C}$, consider the confluent
hypergeometric equation on $r > 0$,

$$r u'' + (k + 1 - r) u' + \lambda u = 0.$$

Let $P$ be Kummer's function $M(-\lambda, k + 1, \cdot)$, the series
${}_1F_1(-\lambda; k + 1; \cdot)$ with complex parameters. G. Teschl, *Mathematical Methods in
Quantum Mechanics* (2nd ed., §10.4: (10.62), p. 268; (10.67), pp. 268–269; Problem 10.10,
p. 271) (not read; unverified) gives this equation and its regular series, and poses as an
exercise that as $r \downarrow 0$ every solution independent of $P$ is asymptotic to a nonzero
multiple of $\log r$ when $k = 0$ and of $r^{-k}$ when $k \ge 1$, and that for the measure
$r^k e^{-r} \, dr$ all solutions are square integrable near zero when $k = 0$ (limit circle),
while for $k \ge 1$ only multiples of $P$ are (limit point). The target statement also asks that
$P$ be an entire solution with $P(0) = 1$ and, for real $\lambda$, that on the reals it agree with
Kummer's function $M(-\lambda, k + 1, \cdot)$ of real parameters. Here a solution is twice
differentiable on $(0, \infty)$, independent of $P$ means not a constant multiple of $P$ there, and
square integrability near zero means that on some interval $(0, \varepsilon)$ the solution is almost
everywhere equal to an element of $L^2$ for the measure $r^k e^{-r} \, dr$ restricted there; it
is asked near zero only, not at infinity.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§10.4, Problem 10.10, p. 271;
(10.62), p. 268; (10.67), pp. 268–269; Theorem 9.9,
p. 227) (not read; unverified)][teschl2014mathematical]. -/
theorem_wanted laguerre_endpoint_second_solution (k : ℕ) (lam : ℂ) :
    let P : ℂ → ℂ := fun z =>
      MetaMathlibExt.GeneralizedHypergeometric.generalizedHypergeometricValue {-lam}
        {(k : ℂ) + 1} z
    let IsSolution : (ℝ → ℂ) → Prop := fun u => ∀ r : ℝ, 0 < r →
      DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r ∧
        (r : ℂ) * deriv (deriv u) r + ((k : ℂ) + 1 - r) * deriv u r + lam * u r = 0
    let IsMultipleOfP : (ℝ → ℂ) → Prop := fun u => ∃ c : ℂ, ∀ r : ℝ, 0 < r → u r = c * P r
    let w : Measure ℝ := (volume : Measure ℝ).withDensity fun r =>
      ENNReal.ofReal (r ^ k * Real.exp (-r))
    let SqIntegrableNearZero : (ℝ → ℂ) → Prop := fun u => ∃ ε : ℝ, 0 < ε ∧
      ∃ g : Lp ℂ 2 (w.restrict (Set.Ioo 0 ε)), u =ᵐ[w.restrict (Set.Ioo 0 ε)] ⇑g
    (Differentiable ℂ P ∧ P 0 = 1 ∧ IsSolution (fun r => P r) ∧
        ∀ μ : ℝ, lam = μ → ∀ r : ℝ, P r =
          (MetaMathlibExt.GeneralizedHypergeometric.confluentHypergeometric (-μ) (k + 1) r : ℂ)) ∧
      (∀ u, IsSolution u → ¬ IsMultipleOfP u →
        ∃ c : ℂ, c ≠ 0 ∧
          (k = 0 → u ~[𝓝[>] 0] fun r => c * (Real.log r : ℂ)) ∧
          (1 ≤ k → u ~[𝓝[>] 0] fun r => c * ((r ^ k : ℝ) : ℂ)⁻¹)) ∧
      (k = 0 → ∀ u, IsSolution u → SqIntegrableNearZero u) ∧
      (1 ≤ k → ∀ u, IsSolution u → (SqIntegrableNearZero u ↔ IsMultipleOfP u))

end MathlibExt.Analysis.SpecialFunctions.LaguerreEndpointWanted
