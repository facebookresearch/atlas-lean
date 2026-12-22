/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Supremum and multiplication estimates for the interval Dirichlet Laplacian
-/

public section

namespace WantedExt.Analysis.Calculus.DirichletSupNormWanted

open MeasureTheory Set

/-- **Dirichlet sup norm and relative operator bound zero.** On complex $L^2(0,1)$ with Lebesgue
measure, let $Af=-f''$ on the $H^2$ functions with $f(0)=f(1)=0$. We use representatives $f,f'$
that are absolutely continuous on $[0,1]$, with successive derivatives $f',f''$ almost everywhere
on $(0,1)$ and $f''$ square integrable. There is no boundary condition on $f'$.

For every $\varepsilon>0$ and every $f$ in this domain,

$$\left(\sup_{x\in[0,1]} |f(x)|\right)^2 \le
\frac{\varepsilon}{2}\|f''\|_2^2 + \frac{1}{2\varepsilon}\|f\|_2^2.$$

For every $q\in L^2(0,1)$, the product $qf$ belongs to $L^2(0,1)$ throughout the domain of $A$.
For each $\delta>0$ there is a real $b$ depending only on $q$ and $\delta$ such that
$\|qf\|_2 \le \delta\|Af\|_2 + b\|f\|_2$ for all such $f$.

Source: The ATLAS roadmap cites [G. Teschl, *Mathematical Methods in Quantum Mechanics*
(2nd ed., AMS, 2014, §6.1, Problem 6.2, p. 160; (6.1), p. 157;
(2.120)–(2.122), pp. 95–96)][teschl2014mathematical] (not read; unverified). -/
theorem_wanted dirichlet_sup_norm_and_relative_bound_zero :
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let dirichlet (f f' f'' : ℝ → ℂ) : Prop :=
      AbsolutelyContinuousOnInterval f 0 1 ∧ AbsolutelyContinuousOnInterval f' 0 1 ∧
      (∀ᵐ x ∂μ, HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x) ∧
      MemLp f'' 2 μ ∧ f 0 = 0 ∧ f 1 = 0
    (∀ ε : ℝ, 0 < ε → ∀ f f' f'', dirichlet f f' f'' →
      (sSup ((fun x ↦ ‖f x‖) '' Icc 0 1)) ^ 2 ≤
        ε / 2 * lpNorm f'' 2 μ ^ 2 + 1 / (2 * ε) * lpNorm f 2 μ ^ 2) ∧
    ∀ q : ℝ → ℂ, MemLp q 2 μ →
      (∀ f f' f'', dirichlet f f' f'' → MemLp (q * f) 2 μ) ∧
      ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, ∀ f f' f'', dirichlet f f' f'' →
        lpNorm (q * f) 2 μ ≤ δ * lpNorm (-f'') 2 μ + b * lpNorm f 2 μ

end WantedExt.Analysis.Calculus.DirichletSupNormWanted
