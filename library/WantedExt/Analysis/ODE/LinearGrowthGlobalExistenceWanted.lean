/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Global existence of solutions under a linear growth bound

`global_existence_of_linear_growth` states that, for a continuous vector field on
`ℝ × ℝⁿ` whose Euclidean norm grows at most linearly in the state on every time window
`[-T, T]`, every solution of an initial value problem on an open interval is the restriction of
a solution defined for all times.

## Main statements

* `global_existence_of_linear_growth` (wanted).

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode]
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace WantedExt.Analysis.ODE.LinearGrowthGlobalExistenceWanted

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **Global existence of solutions under a linear growth bound.** Let $n$ be a natural number,
let $\mathbb{R}^n$ be the Euclidean space `E n` with its Euclidean norm $|\cdot|$, and let
$f : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be continuous. Suppose that for every
$T > 0$ there are real numbers $M$ and $L$ (depending on $T$) with
$$|f(t, x)| \le M + L\,|x| \qquad \text{for all } t \in [-T, T] \text{ and } x \in \mathbb{R}^n.$$
Let $t_0 \in \mathbb{R}$ and $x_0 \in \mathbb{R}^n$, let $I \subseteq \mathbb{R}$ be an open
interval (open and order-connected, possibly unbounded) containing $t_0$, and let
$x : \mathbb{R} \to \mathbb{R}^n$ satisfy $x(t_0) = x_0$ and, at every $t \in I$, be
differentiable with $x'(t) = f(t, x(t))$. Then there is $y : \mathbb{R} \to \mathbb{R}^n$ with
$y(t_0) = x_0$, differentiable at every $t \in \mathbb{R}$ with $y'(t) = f(t, y(t))$, and equal to
$x$ on $I$: every solution of $\dot x = f(t, x)$, $x(t_0) = x_0$ on an open interval containing
$t_0$ is the restriction of a solution defined on all of $\mathbb{R}$. Values of $x$ outside $I$
play no role.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.6,
Theorem 2.17, (2.66))][teschl2012ode]. -/
theorem_wanted global_existence_of_linear_growth (n : ℕ) (f : ℝ × E n → E n)
    (hf : Continuous f)
    (hgrowth : ∀ T : ℝ, 0 < T → ∃ M L : ℝ, ∀ t ∈ Icc (-T) T, ∀ x : E n,
      ‖f (t, x)‖ ≤ M + L * ‖x‖)
    (t₀ : ℝ) (x₀ : E n) (I : Set ℝ) (hI : IsOpen I) (hIconn : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (x : ℝ → E n) (hx₀ : x t₀ = x₀) (hx : ∀ t ∈ I, HasDerivAt x (f (t, x t)) t) :
    ∃ y : ℝ → E n, y t₀ = x₀ ∧ (∀ t : ℝ, HasDerivAt y (f (t, y t)) t) ∧ EqOn y x I

end WantedExt.Analysis.ODE.LinearGrowthGlobalExistenceWanted
