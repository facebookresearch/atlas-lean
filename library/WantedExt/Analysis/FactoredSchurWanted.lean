/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace WantedExt.Analysis.FactoredSchurWanted

/-- **Factored Schur bound for an integral operator.** Let $(X,\mu)$ and $(Y,\nu)$ be
$\sigma$-finite measure spaces, and let $1 \le p \le \infty$ and $1/p+1/q=1$, with
$1/\infty=0$. Let $K : X \times Y \to \mathbb{C}$ be jointly measurable, and let
$A,B : X \times Y \to [0,\infty)$ be jointly measurable factors satisfying
$|K(x,y)| \le A(x,y)B(x,y)$ for every $x,y$. Suppose finite constants
$C_A,C_B \ge 0$ satisfy $\|A(x,\cdot)\|_{L^q(\nu)} \le C_A$ for
$\mu$-almost every $x$ and $\|B(\cdot,y)\|_{L^p(\mu)} \le C_B$ for
$\nu$-almost every $y$. Then there is a bounded complex-linear operator
$T : L^p(Y,\nu) \to L^p(X,\mu)$ with $\|T\| \le C_A C_B$ such that, for every
$f \in L^p(Y,\nu)$, the integral $\int_Y K(x,y)f(y)\,d\nu(y)$ converges absolutely
for $\mu$-almost every $x$ and equals $(Tf)(x)$ there.

Source: [Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed.,
AMS Graduate Studies in Mathematics 157 (§0.6, Lemma 0.36, (0.74)–(0.75), p. 34;
the $\sigma$-finite setting on p. 30)][teschl2014mathematical]. -/
theorem_wanted factored_schur_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (p q : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hpq : p.HolderConjugate q)
    (K : X → Y → ℂ) (A B : X → Y → ℝ≥0) (C_A C_B : ℝ≥0)
    (hK : Measurable (Function.uncurry K))
    (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry B))
    (hmajorant : ∀ x y, ‖K x y‖ ≤ (A x y : ℝ) * (B x y : ℝ))
    (hrow : ∀ᵐ x ∂μ, eLpNorm (A x) q ν ≤ (C_A : ℝ≥0∞))
    (hcol : ∀ᵐ y ∂ν, eLpNorm (fun x => B x y) p μ ≤ (C_B : ℝ≥0∞)) :
    ∃ T : Lp ℂ p ν →L[ℂ] Lp ℂ p μ,
      ‖T‖ ≤ (C_A : ℝ) * (C_B : ℝ) ∧
      ∀ f : Lp ℂ p ν, ∀ᵐ x ∂μ,
        Integrable (fun y => K x y * f y) ν ∧
        (T f) x = ∫ y, K x y * f y ∂ν

end WantedExt.Analysis.FactoredSchurWanted
