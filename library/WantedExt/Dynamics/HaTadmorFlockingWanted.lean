/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.CuckerSmaleFlockingModel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Ha–Tadmor dissipative flocking inequality

This module states, as a wanted theorem, the dissipative inequalities of Ha and Tadmor for the
Cucker–Smale system: along a global $C^1$ solution, the $L^2$ position and velocity fluctuation
norms $X$ and $V$ satisfy $\frac{d}{dt} X^2 \le 2 X V$ and
$\frac{d}{dt} V^2 \le -2 \lambda \psi(2 X) V^2$, and the continuous functional
$V + \lambda \int_0^X \psi(2 s)\,ds$ is nonincreasing.

## Main statements

* `ha_tadmor_dissipative_flocking`: the statement above, in two numbered items.

## References

* [S.-Y. Ha and E. Tadmor, *From particle to kinetic and hydrodynamic descriptions of flocking*
  (Theorem 3.1)][ha2008particle] (not read; unverified)
* [S.-Y. Ha and J.-G. Liu, *A simple proof of the Cucker–Smale flocking dynamics and mean-field
  limit* (Lemma 2.1 and Theorem 2.2)][ha2009simple] (not read; unverified)
-/

public section

namespace WantedExt.Dynamics.HaTadmorFlockingWanted

open Set WantedExt.Dynamics.CuckerSmaleFlockingModel

/-- **Ha–Tadmor dissipative flocking inequality.** Let $(x(t), v(t))$ be a global $C^1$ solution
of the $N$-agent Cucker–Smale system ($N \ge 2$, $\lambda > 0$) with bounded continuous
nonincreasing weight $\psi : [0, \infty) \to (0, \infty)$, and let $X(t), V(t) \ge 0$ be the
$L^2$ position and velocity fluctuation norms. Then:

1. (Exact energy dissipation and norm bounds.) For all $t \ge 0$,
   $\frac{d}{dt} X(t)^2 \le 2 X(t) V(t)$ and
   $\frac{d}{dt} V(t)^2 \le -2 \lambda \psi(2 X(t)) V(t)^2$. In particular, $V(t)$ is
   nonincreasing on $[0, \infty)$, and at every $t \ge 0$ where $X(t) > 0$ (respectively
   $V(t) > 0$), $\dot X(t) \le V(t)$ (respectively $\dot V(t) \le -\lambda \psi(2 X(t)) V(t)$).
2. (Ha–Liu Lyapunov monotonicity.) The continuous functional
   $\mathcal E(t) = V(t) + \lambda \int_0^{X(t)} \psi(2 s)\,ds$ is nonincreasing on
   $[0, \infty)$: for all $t \ge 0$, $\mathcal E(t) \le \mathcal E(0)$, that is,
   $V(t) + \lambda \int_{X(0)}^{X(t)} \psi(2 s)\,ds \le V(0)$.

Here the system is main's `cuckerSmaleField` for $N$ agents in $\mathbb R^d$ ($d \ge 1$), whose
weight hypothesis `IsCommunicationWeight ψ` (positive, bounded, nonincreasing and locally
Lipschitz on $[0, \infty)$) is the weight of the Cucker–Smale system as that page defines it:
local Lipschitz continuity, which the statement above does not list, comes from that definition,
and it implies the continuity listed above. A global $C^1$ solution is a pair of
curves $x, v$ that is continuously differentiable on $[0, \infty)$ with derivative the vector
field at every $t \ge 0$ (one-sided at $t = 0$). $X$ and $V$ are main's `fluctuation` of $x$ and
of $v$, and every time derivative is taken within $[0, \infty)$.

Source: as stated on the repository page `graph/roadmap/Dynamics/smooth-dynamics/`
`synchronization-and-collective-motion/ha-tadmor-dissipative-flocking-inequality.md`, which
credits [S.-Y. Ha and E. Tadmor, *From particle to kinetic and hydrodynamic descriptions of
flocking* (Theorem 3.1)][ha2008particle] (not read; unverified) and [S.-Y. Ha and J.-G. Liu, *A
simple proof of the Cucker–Smale flocking dynamics and mean-field limit* (Lemma 2.1 and
Theorem 2.2)][ha2009simple] (not read; unverified). -/
public theorem_wanted ha_tadmor_dissipative_flocking (N d : ℕ) (hN : 2 ≤ N) (hd : 1 ≤ d)
    (ψ : ℝ → ℝ) (hψ : IsCommunicationWeight ψ) (lam : ℝ) (hlam : 0 < lam)
    (x v : ℝ → Positions N d)
    (hC1 : ContDiffOn ℝ 1 (fun s => (x s, v s)) (Ici 0))
    (hsol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => (x s, v s))
      ((cuckerSmaleField N d hN hd ψ hψ lam hlam).1 (x t, v t)) (Ici 0) t) :
    -- 1. Exact energy dissipation and norm bounds.
    ((∀ t ∈ Ici (0 : ℝ),
        DifferentiableWithinAt ℝ (fun s => fluctuation N d x s ^ 2) (Ici 0) t ∧
          derivWithin (fun s => fluctuation N d x s ^ 2) (Ici 0) t ≤
            2 * fluctuation N d x t * fluctuation N d v t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        DifferentiableWithinAt ℝ (fun s => fluctuation N d v s ^ 2) (Ici 0) t ∧
          derivWithin (fun s => fluctuation N d v s ^ 2) (Ici 0) t ≤
            -2 * lam * ψ (2 * fluctuation N d x t) * fluctuation N d v t ^ 2) ∧
      AntitoneOn (fluctuation N d v) (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < fluctuation N d x t →
        DifferentiableWithinAt ℝ (fluctuation N d x) (Ici 0) t ∧
          derivWithin (fluctuation N d x) (Ici 0) t ≤ fluctuation N d v t) ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < fluctuation N d v t →
        DifferentiableWithinAt ℝ (fluctuation N d v) (Ici 0) t ∧
          derivWithin (fluctuation N d v) (Ici 0) t ≤
            -lam * ψ (2 * fluctuation N d x t) * fluctuation N d v t)) ∧
    -- 2. Ha–Liu Lyapunov monotonicity.
    (ContinuousOn (fun t => fluctuation N d v t +
        lam * (∫ s in (0 : ℝ)..fluctuation N d x t, ψ (2 * s))) (Ici 0) ∧
      AntitoneOn (fun t => fluctuation N d v t +
        lam * (∫ s in (0 : ℝ)..fluctuation N d x t, ψ (2 * s))) (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ), fluctuation N d v t +
        lam * (∫ s in fluctuation N d x 0..fluctuation N d x t, ψ (2 * s)) ≤ fluctuation N d v 0)

end WantedExt.Dynamics.HaTadmorFlockingWanted
