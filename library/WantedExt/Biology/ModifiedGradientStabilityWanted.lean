/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Classical.ModifiedGradientStability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Bornology.Basic

/-!
# Asymptotic stability and basins of fitness maxima under modified-gradient dynamics

* `isAsymptoticallyStable`: the statement that, for an open set $D$, a twice continuously
  differentiable function $f$ on $D$ with a strict local maximum at $\bar x \in D$ that is an
  isolated critical point, and continuously differentiable positive semi-definite matrices $P(t)$
  whose quadratic forms are bounded below by $\ell(t)|v|^2$ for a continuous $\ell$ with
  $\int_0^\infty \ell = \infty$, the maximum is an asymptotically stable equilibrium of
  $x' = P(t)\,\nabla f(x)$ with a radius of attraction not depending on the starting time.
* `tendsto_of_mem_basin`: the statement that, under the same hypotheses, every solution starting in
  a bounded connected level region about $\bar x$ whose closure lies in $D$, on whose boundary $f$
  is constant and whose closure holds no other critical point, converges to $\bar x$.
-/

public section

namespace WantedExt.Biology.ModifiedGradientStabilityWanted

open Domains.Biology.PopulationGenetics.Classical.ModifiedGradientStability
open Filter Topology Metric Set Matrix MeasureTheory

/-- **Asymptotic stability of a fitness maximum under modified-gradient dynamics.** Consider the
modified-gradient system $x' = P(t)\,\nabla f(x)$, with $P(t)$ the genetic variance-covariance
matrix and $f$ the log mean fitness, and assume:

* (H0) $D \subseteq \mathbb R^n$ is open, $f$ is continuously differentiable on $D$ with a
  continuously differentiable gradient, and for every $t \ge 0$ the $n \times n$ matrix $P(t)$ is
  positive semi-definite, its entries being continuously differentiable functions of $t \ge 0$;
* (H1) $f$ has a strict local maximum at $\bar x \in D$: $f(x) < f(\bar x)$ for every
  $x \neq \bar x$ in some ball about $\bar x$;
* (H2) $\bar x$ is an isolated critical point of $f$: $\nabla f(x) \neq 0$ for every
  $x \neq \bar x$ in some ball about $\bar x$;
* (H3) there is a continuous function $\ell$ with $\ell(t)\,|v|^2 \le v^\top P(t)\,v$ for all
  $t \ge 0$ and all $v \in \mathbb R^n$, and $\int_0^\infty \ell(t)\,dt = \infty$.

Reading the page's eigenvalue condition $\int_0^\infty \lambda_1(P(t))\,dt = \infty$ as (H3), which
is equivalent to it for continuous $P$, is introduced here, as are an open $D$ that need not be
connected and the restriction to solutions on the whole half-line $[t_0, \infty)$.

B. J. Ridenhour and J. R. Ridenhour, *Stability of equilibria in quantitative genetic models based
on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50, Section 2 (hypotheses H0–H3,
Theorem 1), with locators in the numbering of the preprint *Stability of equilibria in
modified-gradient systems*, arXiv:1608.04423 (not read; unverified), as the page credits it,
states that under (H0)–(H3) the maximum $\bar x$ is uniformly asymptotically stable.

This statement asserts that $\bar x$ is uniformly stable and that there is $\delta > 0$ such
that, for every starting time $t_0 \ge 0$, every solution from $t_0$ in $D$ with
$|x(t_0) - \bar x| < \delta$ converges to $\bar x$.

Source: as stated on the repository page *Stability of fitness maxima under
modified-gradient dynamics with a time-varying G-matrix*
(`stability-of-fitness-maxima-under-modified-gradient-dynamics.md` in
`stability-under-a-time-varying-g-matrix` under
`graph/roadmap/Biology/quantitative-genetics/lande-s-selection-gradient`),
which credits B. J. Ridenhour and J. R. Ridenhour, *Stability of equilibria in quantitative
genetic models based on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50, Section 2
(hypotheses H0–H3, Theorem 1), with locators in the numbering of the preprint *Stability of
equilibria in modified-gradient systems*, arXiv:1608.04423 (not read; unverified). -/
theorem_wanted isAsymptoticallyStable {n : ℕ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hPc : ∀ i j, ContDiffOn ℝ 1 (fun t => P t i j) (Ici 0)) (hP : ∀ t, 0 ≤ t → (P t).PosSemidef)
    (hz : z ∈ D) (hmax : ∃ r > 0, ∀ x ∈ ball z r, x ≠ z → f x < f z)
    (hcrit : ∃ r > 0, ∀ x ∈ ball z r, x ≠ z → gradient f x ≠ 0)
    (hℓ : ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧
      (∀ t, 0 ≤ t → ∀ v : Fin n → ℝ, ℓ t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P t *ᵥ v)) ∧
      ∫⁻ t in Ici 0, ENNReal.ofReal (ℓ t) = ⊤) :
    IsAsymptoticallyStable P f D z

/-- **Basin of attraction of a fitness maximum under modified-gradient dynamics.** Consider the
modified-gradient system $x' = P(t)\,\nabla f(x)$ under the hypotheses (H0)–(H3) of the
asymptotic-stability statement: $D \subseteq \mathbb R^n$ open, $f$ twice continuously
differentiable on $D$, $P(t)$ with continuously differentiable entries and positive semi-definite
for $t \ge 0$, a strict local maximum $\bar x \in D$ of $f$ that is an isolated critical point, and
a continuous $\ell$ with $\ell(t)\,|v|^2 \le v^\top P(t)\,v$ for $t \ge 0$ and
$\int_0^\infty \ell = \infty$. Let $M = f(\bar x)$, let $c < M$, and let $E_{c,\bar x}$ be the
connected component containing $\bar x$ of the set
$\{\bar x\} \cup \{x \in D : c < f(x) < M\}$. Assume:

* (H4) $E_{c,\bar x}$ is bounded and its closure lies in $D$;
* (H5) $f = c$ on the boundary of $E_{c,\bar x}$;
* (H6) $f$ has no critical point in the closure of $E_{c,\bar x}$ other than $\bar x$.

Taking the level set inside $D$ and reading (H3) through a continuous lower bound $\ell$ are
introduced here, as are an open $D$ that need not be connected and the restriction to solutions on
the whole half-line $[t_0, \infty)$.

B. J. Ridenhour and J. R. Ridenhour, *Stability of equilibria in quantitative genetic models based
on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50, Section 3 (Theorem 2), with
locators in the numbering of the preprint *Stability of equilibria in modified-gradient systems*,
arXiv:1608.04423 (not read; unverified), as the page credits it, states that every solution of
the system starting in $E_{c,\bar x}$ then converges to $\bar x$: for every starting time
$t_0 \ge 0$, every solution from $t_0$ in $D$ with $x(t_0) \in E_{c,\bar x}$ tends to $\bar x$ as
$t \to \infty$.

Source: as stated on the repository page *Stability of fitness maxima under
modified-gradient dynamics with a time-varying G-matrix*
(`stability-of-fitness-maxima-under-modified-gradient-dynamics.md` in
`stability-under-a-time-varying-g-matrix` under
`graph/roadmap/Biology/quantitative-genetics/lande-s-selection-gradient`),
which credits B. J. Ridenhour and J. R. Ridenhour, *Stability of equilibria in quantitative
genetic models based on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50, Section 3
(Theorem 2), with locators in the numbering of the preprint *Stability of equilibria in
modified-gradient systems*, arXiv:1608.04423 (not read; unverified). -/
theorem_wanted tendsto_of_mem_basin {n : ℕ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (hPc : ∀ i j, ContDiffOn ℝ 1 (fun t => P t i j) (Ici 0)) (hP : ∀ t, 0 ≤ t → (P t).PosSemidef)
    (hz : z ∈ D) (hmax : ∃ r > 0, ∀ x ∈ ball z r, x ≠ z → f x < f z)
    (hcrit : ∃ r > 0, ∀ x ∈ ball z r, x ≠ z → gradient f x ≠ 0)
    (hℓ : ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧
      (∀ t, 0 ≤ t → ∀ v : Fin n → ℝ, ℓ t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P t *ᵥ v)) ∧
      ∫⁻ t in Ici 0, ENNReal.ofReal (ℓ t) = ⊤)
    {c : ℝ} (hc : c < f z)
    (hbdd : Bornology.IsBounded
      (connectedComponentIn ({z} ∪ {x | x ∈ D ∧ c < f x ∧ f x < f z}) z))
    (hcl : closure (connectedComponentIn ({z} ∪ {x | x ∈ D ∧ c < f x ∧ f x < f z}) z) ⊆ D)
    (hbdry : ∀ x ∈ frontier (connectedComponentIn ({z} ∪ {x | x ∈ D ∧ c < f x ∧ f x < f z}) z),
      f x = c)
    (hnocrit : ∀ x ∈ closure (connectedComponentIn ({z} ∪ {x | x ∈ D ∧ c < f x ∧ f x < f z}) z),
      x ≠ z → gradient f x ≠ 0) :
    ∀ t₀, 0 ≤ t₀ → ∀ x, IsSolution P f D t₀ x →
      x t₀ ∈ connectedComponentIn ({z} ∪ {x | x ∈ D ∧ c < f x ∧ f x < f z}) z →
      Tendsto x atTop (𝓝 z)

end WantedExt.Biology.ModifiedGradientStabilityWanted
