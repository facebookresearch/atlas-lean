/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Classical solutions of a first-order initial value problem

For an open set `U ⊆ ℝ × ℝⁿ`, a field `f` continuous on `U` and initial data `(t₀, x₀) ∈ U`,
this file defines

* `IsClassicalIVPSolution U f t₀ x₀ I u`: `I` is an open interval containing `t₀`, and `u` is
  continuously differentiable on `I`, starts at `u t₀ = x₀`, keeps its graph over `I` in `U`, and
  has derivative `f t (u t)` at every `t ∈ I`.

## Implementation notes

The space `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`. The field is curried, `f t x`, and only its values
on `U` matter; continuity is asked of `(t, x) ↦ f t x` on `U`. The map `u` is a function on `ℝ`,
and only its values on `I` matter. An open interval is an open order-connected set, so it may be
unbounded on either side. The standing data (`U` open, `f` continuous on `U`, `(t₀, x₀) ∈ U`) are
part of the predicate.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode]
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE

/-- **Classical solution of a first-order initial value problem.** Let
$U \subseteq \mathbb{R} \times \mathbb{R}^n$ be open, let $f : U \to \mathbb{R}^n$ be
continuous, and fix $(t_0, x_0) \in U$. On an open interval $I$ containing $t_0$, a solution of
the initial value problem $x' = f(t, x)$, $x(t_0) = x_0$, is a continuously differentiable map
$u : I \to \mathbb{R}^n$ with $u(t_0) = x_0$ such that, for every $t \in I$,

$$
(t, u(t)) \in U \qquad \text{and} \qquad u'(t) = f(t, u(t)).
$$

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§1.2, (1.14) and
(1.16), pp. 6–7; §2.2, (2.10), p. 36; §2.6, pp. 50–51)][teschl2012ode]. -/
def IsClassicalIVPSolution {n : ℕ} (U : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (I : Set ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (IsOpen U ∧ ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2) U ∧
      (t₀, x₀) ∈ U) ∧
    (IsOpen I ∧ I.OrdConnected ∧ t₀ ∈ I) ∧
    ContDiffOn ℝ 1 u I ∧ u t₀ = x₀ ∧
    ∀ t ∈ I, (t, u t) ∈ U ∧ HasDerivAt u (f t (u t)) t

end MathlibExt.Analysis.ODE
