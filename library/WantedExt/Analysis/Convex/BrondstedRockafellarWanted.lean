/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.EpsilonSubdifferential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Brøndsted–Rockafellar approximation of ε-subgradients

On a real Banach space, an ε-subgradient of a proper lower semicontinuous convex function is close
to an exact subgradient at a nearby point.
-/

@[expose] public section

open MetaMathlibExt (convexSubdifferential)
open MathlibExt.Analysis.Convex.EpsilonSubdifferential (epsilonSubdifferential)

namespace WantedExt.Analysis.Convex.BrondstedRockafellarWanted

/-- **Brøndsted–Rockafellar approximation of ε-subgradients.** Let $X$ be a real Banach space and
let $f : X \to (-\infty, \infty]$ be lower semicontinuous and convex, in the sense that its epigraph
$\{(y, r) \in X \times \mathbb{R} : f(y) \le r\}$ is convex. Let $\varepsilon > 0$, let
$f(x) < \infty$, so that $f$ is proper, and let $x^* \in \partial_\varepsilon f(x)$ be an
ε-subgradient of $f$ at $x$: a continuous linear functional with
$f(y) \ge f(x) - \varepsilon + x^*(y - x)$ for all $y$. Then for every $\lambda > 0$ there are
$\bar x \in X$ and a continuous linear functional $\bar x^*$ on $X$ with
$$\|\bar x - x\| \le \lambda, \qquad \|\bar x^* - x^*\| \le \varepsilon / \lambda, \qquad
\bar x^* \in \partial f(\bar x),$$
where the second norm is the dual norm and $\bar x^* \in \partial f(\bar x)$ means that $f(\bar x)$
is finite and $f(y) \ge f(\bar x) + \bar x^*(y - \bar x)$ for all $y$. In particular there are such
$\bar x$ and $\bar x^*$ with both distances at most $\sqrt{\varepsilon}$.

Source: [A. Brøndsted and R. T. Rockafellar, "On the subdifferentiability of convex functions",
*Proceedings of the American Mathematical Society* 16(4) (1965), 605–611 (Section 3, the Lemma and
its proof, (3.2)–(3.4) (pp. 608–609))][brondsted1965subdifferentiability]. -/
theorem_wanted brondsted_rockafellar_approximation {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {f : X → EReal} (hbot : ∀ y, f y ≠ ⊥)
    (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous f)
    {ε : ℝ} (hε : 0 < ε) {x : X} (hx : f x < ⊤) {g : X →L[ℝ] ℝ}
    (hg : g ∈ epsilonSubdifferential f x ε) :
    (∀ lam : ℝ, 0 < lam → ∃ (x' : X) (g' : X →L[ℝ] ℝ),
      ‖x' - x‖ ≤ lam ∧ ‖g' - g‖ ≤ ε / lam ∧ g' ∈ convexSubdifferential f x') ∧
    ∃ (x' : X) (g' : X →L[ℝ] ℝ),
      ‖x' - x‖ ≤ √ε ∧ ‖g' - g‖ ≤ √ε ∧ g' ∈ convexSubdifferential f x'

end WantedExt.Analysis.Convex.BrondstedRockafellarWanted
