/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Connected.Basic

/-! # Carathéodory's adiabatic inaccessibility theorem for the existence of entropy -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open Set Filter Topology
open scoped ContDiff

/-- **Piecewise $C^1$ adiabatic curves.** A curve $\gamma : \mathbb{R} \to \mathbb{R}^n$,
considered on the parameter interval $[0, 1]$, is a piecewise $C^1$ adiabatic curve for the
$1$-form $\omega = \sum_{i=1}^n a_i(x)\, dx^i$ when:

* there is a partition $0 = t_0 < t_1 < \dots < t_k = 1$ such that $\gamma$ is $C^1$ on each
  closed piece $[t_j, t_{j+1}]$ (one-sided derivatives at the break points); and
* $\sum_i a_i(\gamma(s))\, \gamma_i'(s) = 0$ at every $s \in (0, 1)$ at which $\gamma$ is
  differentiable.

Source: C. Carathéodory, *Untersuchungen über die Grundlagen der Thermodynamik*, Mathematische
Annalen 67 (1909), no. 3, 355–386, https://doi.org/10.1007/bf01450409, §4, p. 369 (curves
satisfying the Pfaffian equation (16)). The piecewise $C^1$ class is part of this
formalization. -/
def IsAdiabaticCurve {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  (∃ (k : ℕ) (t : Fin (k + 1) → ℝ), t 0 = 0 ∧ t (Fin.last k) = 1 ∧ StrictMono t ∧
    ∀ j : Fin k, ContDiffOn ℝ 1 γ (Icc (t j.castSucc) (t j.succ))) ∧
  ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ s → ∑ i, a (γ s) i * deriv γ s i = 0

/-- **Carathéodory's adiabatic inaccessibility theorem.** Let $n \ge 2$, let
$D \subseteq \mathbb{R}^n$ be open and connected, and let $\omega = \sum_{i=1}^n a_i(x)\, dx^i$ be
a $1$-form whose coefficient map $x \mapsto (a_1(x), \dots, a_n(x))$ is $C^\infty$ on $D$, with
$\omega(x) \ne 0$ for every $x \in D$. For an open $U \subseteq D$ and $x \in U$ let
$\mathcal{A}_U(x)$ be the set of endpoints $\gamma(1)$ of piecewise $C^1$ adiabatic curves
$\gamma$ for $\omega$ with $\gamma(0) = x$ and $\gamma(s) \in U$ for all $s \in [0, 1]$. Assume
*Carathéodory's principle*: for every $x \in D$ and every open $U \subseteq D$ containing $x$, the
set $\mathcal{A}_U(x)$ is not a neighborhood of $x$. Then:

1. $\omega \wedge d\omega = 0$ at every point of $D$, in coordinates: for all indices $i, j, k$,
   $a_i (\partial_j a_k - \partial_k a_j) + a_j (\partial_k a_i - \partial_i a_k) +
   a_k (\partial_i a_j - \partial_j a_i) = 0$, where $\partial_j f(x)$ is the Fréchet
   derivative of $f$ at $x$ applied to the $j$-th standard basis vector (for $i < j < k$ the left
   side is the coefficient of $dx^i \wedge dx^j \wedge dx^k$ in $\omega \wedge d\omega$); and
2. every $x_0 \in D$ has a connected open neighborhood $V \subseteq D$ with functions
   $T, S : \mathbb{R}^n \to \mathbb{R}$ that are $C^\infty$ on $V$, with $T > 0$ on $V$,
   $dS \ne 0$ on $V$, and $\omega = T\, dS$ on $V$, that is,
   $a_i(x) = T(x)\, \partial_i S(x)$ for every $x \in V$ and every $i$, where $\partial_i S(x)$
   is as in item 1.

Source: C. Carathéodory, *Untersuchungen über die Grundlagen der Thermodynamik*, Mathematische
Annalen 67 (1909), no. 3, 355–386, https://doi.org/10.1007/bf01450409, §4 (Hilfssatz),
pp. 369–370, and §2, Axiom II, p. 363. The source proves that a Pfaffian form
$dx_0 + X_1\, dx_1 + \dots + X_n\, dx_n$ with continuous, differentiable coefficients has a
multiplier that makes it an exact differential when every neighborhood of every point contains
points that cannot be reached from it along curves satisfying the equation. The cited source
does not state the accessibility condition inside each open set $U$, the sign normalization
$T > 0$, the smoothness of $T$ and $S$, or the condition $\omega \wedge d\omega = 0$; they are
part of the statement to prove. -/
public theorem_wanted caratheodory_adiabatic_inaccessibility {n : ℕ} (hn : 2 ≤ n)
    (D : Set (Fin n → ℝ)) (hDo : IsOpen D) (hDc : IsConnected D)
    (a : (Fin n → ℝ) → Fin n → ℝ) (ha : ContDiffOn ℝ ∞ a D) (ha0 : ∀ x ∈ D, a x ≠ 0) :
    let access : Set (Fin n → ℝ) → (Fin n → ℝ) → Set (Fin n → ℝ) := fun U x =>
      {y | ∃ γ : ℝ → Fin n → ℝ, IsAdiabaticCurve a γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U}
    (∀ x ∈ D, ∀ U : Set (Fin n → ℝ), IsOpen U → U ⊆ D → x ∈ U → access U x ∉ 𝓝 x) →
    (∀ x ∈ D, ∀ i j k : Fin n,
      let dω : Fin n → Fin n → ℝ := fun p q =>
        fderiv ℝ (fun y => a y q) x (Pi.single p 1) - fderiv ℝ (fun y => a y p) x (Pi.single q 1)
      a x i * dω j k + a x j * dω k i + a x k * dω i j = 0) ∧
    ∀ x₀ ∈ D, ∃ V : Set (Fin n → ℝ), IsOpen V ∧ IsConnected V ∧ x₀ ∈ V ∧ V ⊆ D ∧
      ∃ T S : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ∞ T V ∧ ContDiffOn ℝ ∞ S V ∧
        (∀ x ∈ V, 0 < T x) ∧ (∀ x ∈ V, fderiv ℝ S x ≠ 0) ∧
        ∀ x ∈ V, ∀ i : Fin n, a x i = T x * fderiv ℝ S x (Pi.single i 1)

end WantedExt.Chemistry.ThermodynamicsCoagulation
