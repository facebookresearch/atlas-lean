/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Control.ReachableSets
public import MathlibExt.Dynamics.HeteroclinicLoop

/-!
# Forward attraction to a bounded heteroclinic loop: stated results

For the planar system $\dot x = y + x^2 + \tfrac14 x(1 - y - 2x^2)$, $\dot y = -2x(1 + y)$, the
open lens $D = \{-1 < y < 1 - 2x^2\}$ and the loop $B$ made of the arcs of the line $y = -1$ and
of the parabola $y = 1 - 2x^2$ with $-1 \le x \le 1$, this module states, as a wanted result:
that each open arc of $B$ is the orbit of a solution that runs from one of the points $(\pm1, -1)$
to the other; that solutions starting in $D$ exist for all forward time; that every solution
starting in $D \setminus \{(0,0)\}$ approaches $B$ in forward time; and that some orbit starting in
$D$ tends to $(0,0)$ as $t \to -\infty$ and has the whole loop $B$ as its forward limit set. The
boundary of $D$, the equilibria and the monotone function $H = x^2(1+y) + y^2/2$ are treated in
`MathlibExt.Dynamics.HeteroclinicLoop`.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
  (§7.3, first example after Theorem 7.16 and Figure 7.9, printed pp. 224–225)
  (not read; unverified)][teschl2012ode]
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Dynamics.HeteroclinicLoop

open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)
open MathlibExt.Analysis.Control (forwardOrbit)
open Set Filter Topology

/-- **Forward attraction to a bounded heteroclinic loop.** In the Euclidean plane $\mathbb R^2$,
consider the autonomous system

$$\dot x = y + x^2 + \tfrac14 x(1 - y - 2x^2), \qquad \dot y = -2x(1 + y),$$

with vector field $F$; a solution on a set $I \subseteq \mathbb R$ is a curve
$\gamma\colon \mathbb R \to \mathbb R^2$ with $\gamma'(t) = F(\gamma(t))$ for $t \in I$, the
derivative taken within $I$. Let $D = \{(x, y) : -1 < y < 1 - 2x^2\}$, and let $B$ be the union of
the arc of the line $y = -1$ and the arc of the parabola $y = 1 - 2x^2$ with $-1 \le x \le 1$. For
a point $z$, its forward orbit is the set of the points $\delta(s)$, $s \ge 0$, of the solutions
$\delta$ on $[0, s]$ with $\delta(0) = z$. Then:

1. the open arc $\{(x, 1 - 2x^2) : -1 < x < 1\}$ is the range of a solution on $\mathbb R$ that
   tends to $(-1, -1)$ as $t \to -\infty$ and to $(1, -1)$ as $t \to +\infty$;
2. the open arc $\{(x, -1) : -1 < x < 1\}$ is the range of a solution on $\mathbb R$ that tends to
   $(1, -1)$ as $t \to -\infty$ and to $(-1, -1)$ as $t \to +\infty$;
3. for every point $z \in D$ there is a solution $\gamma$ on $[0, \infty)$ with $\gamma(0) = z$;
4. every solution $\gamma$ on $[0, \infty)$ with $\gamma(0) \in D \setminus \{(0, 0)\}$ approaches
   $B$ in forward time: for every open set $U \supseteq B$ there is a time $T \ge 0$ such that the
   forward orbit of $\gamma(T)$ lies in $U$;
5. there is a solution $\gamma$ on $\mathbb R$ with $\gamma(0) \in D$ that tends to $(0, 0)$ as
   $t \to -\infty$ and whose forward limit set is exactly $B$: the limits of the convergent
   sequences $\gamma(t_n)$ with $t_n \to +\infty$ are exactly the points of $B$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§7.3, first example
after Theorem 7.16 and Figure 7.9, printed pp. 224–225) (not read; unverified)][teschl2012ode]. -/
public theorem_wanted forward_attraction_to_loop :
    (∃ γ : ℝ → Plane, IsIntegralCurve γ (fun _ => field) ∧
        range γ = {p : Plane | p 1 = 1 - 2 * p 0 ^ 2 ∧ -1 < p 0 ∧ p 0 < 1} ∧
        Tendsto γ atBot (𝓝 !₂[-1, -1]) ∧ Tendsto γ atTop (𝓝 !₂[1, -1])) ∧
      (∃ γ : ℝ → Plane, IsIntegralCurve γ (fun _ => field) ∧
        range γ = {p : Plane | p 1 = -1 ∧ -1 < p 0 ∧ p 0 < 1} ∧
        Tendsto γ atBot (𝓝 !₂[1, -1]) ∧ Tendsto γ atTop (𝓝 !₂[-1, -1])) ∧
      (∀ z ∈ lens, ∃ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ => field) (Ici 0) ∧ γ 0 = z) ∧
      (∀ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ => field) (Ici 0) → γ 0 ∈ lens \ {0} →
        ∀ U : Set Plane, IsOpen U → loop ⊆ U → ∃ T, 0 ≤ T ∧ forwardOrbit field (γ T) ⊆ U) ∧
      ∃ γ : ℝ → Plane, IsIntegralCurve γ (fun _ => field) ∧ γ 0 ∈ lens ∧
        Tendsto γ atBot (𝓝 0) ∧
        {q : Plane | ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
          Tendsto (fun n => γ (u n)) atTop (𝓝 q)} = loop

end MathlibExt.Dynamics.HeteroclinicLoop
