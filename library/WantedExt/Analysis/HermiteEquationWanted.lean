/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Analysis.Series.RiemannRearrangement

@[expose] public section

namespace WantedExt.Analysis.HermiteEquationWanted

open MathlibExt.Analysis.Series.RiemannRearrangementWanted

/-- **Hermite's equation and normalized series at zero.** For real order $n$, define
the ordered pair of real functions $(U_n,V_n)$ by summing in order the power series
about zero with coefficients $a_{k+2}=2(k-n)a_k/((k+2)(k+1))$ for every $k\geq0$,
starting at $(a_0,a_1)=(1,0)$ for $U_n$ and $(a_0,a_1)=(0,1)$ for $V_n$:
$U_n(x)$ and $V_n(x)$ equal the ordered sums $\sum_{k=0}^{\infty}a_kx^k$ for every
real $x$, where convergence is in order, $\sum_{k=0}^{N-1}a_kx^k\to y(x)$ as
$N\to\infty$. For each function $y$ in the pair there are a radius $r>0$ and
derivative functions $y'$ and $y''$ on $|x|<r$ with $y$ differentiable with
derivative $y'$, $y'$ differentiable with derivative $y''$, and Hermite's equation
$y''(x)-2xy'(x)+2ny(x)=0$ there.

Source: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*,
sixth edition, version 6.11, §7.2, Example 7.2.3, pp. 339–340; §7.1.3,
equation (7.2), p. 330, for the first two Taylor coefficients,
https://www.jirka.org/diffyqs/diffyqs.pdf. The clauses on ordered sums for
every real $x$ and on twice-differentiability with the equation on some
$|x|<r$ follow the ratio test, §7.1, p. 329 (the radius of convergence is
infinite when the limit $A$ is $0$), and termwise differentiation of a power
series inside its radius, §7.1.4, p. 331; where the source treats the
series only formally, these clauses are the formalization's. -/
public def_wanted hermite_normalized_series (n : ℝ) :
    { UV : (ℝ → ℝ) × (ℝ → ℝ) //
      ∀ b : Bool,
        let y : ℝ → ℝ := if b then UV.2 else UV.1
        ∃ (a : ℕ → ℝ) (r : ℝ) (y' y'' : ℝ → ℝ),
          0 < r ∧
          a 0 = (if b then 0 else 1) ∧
          a 1 = (if b then 1 else 0) ∧
          (∀ k : ℕ,
            a (k + 2) = 2 * ((k : ℝ) - n) * a k /
              (((k : ℝ) + 2) * ((k : ℝ) + 1))) ∧
          (∀ x : ℝ, OrderedHasSum (fun k : ℕ => a k * x ^ k) (y x)) ∧
          ∀ x : ℝ, |x| < r →
            HasFDerivAt y (ContinuousLinearMap.toSpanSingleton ℝ (y' x)) x ∧
            HasFDerivAt y' (ContinuousLinearMap.toSpanSingleton ℝ (y'' x)) x ∧
            y'' x - 2 * x * y' x + 2 * n * y x = 0 }

end WantedExt.Analysis.HermiteEquationWanted
