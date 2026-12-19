/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Domains.Economics.SecondWelfareTheorem
public import MathlibExt.Analysis.Calculus.DotProductGradient

/-!
# Regular equilibrium maps of an exchange economy

An exchange economy has a finite set `ι` of `K` commodities and a finite set `I` of individuals.
Individual `n` has an endowment `e n ∈ ℝ^K_+` and a demand function `x n p y` of prices `p` and
wealth `y`, smooth, homogeneous of degree `0` and satisfying Walras' law `p ⬝ᵥ x n p y = y`; at
prices `p` the individual's wealth is `p ⬝ᵥ e n`. Aggregate excess demand is
`Z(p, e) = ∑ n, (x n p (p ⬝ᵥ e n) - e n)`. With prices normalized by `p ⬝ᵥ p = 1`, the equilibrium
manifold is the set of normalized prices and endowment profiles at which `Z` vanishes. A smooth
map `π` from the endowment profiles of a neighborhood of a point of the equilibrium manifold to
normalized prices is a regular equilibrium map when, for some such demand functions,
`Z(π e, e) = 0` and the price derivative of `Z` at `(π e, e)` has rank `K - 1` (Chiappori, Ekeland,
Kübler and Polemarchakis, Definition 1, there with prices in the closed orthant).
`IsRegularEquilibriumMap` states this for demand functions on the nonzero prices. (`ω` is
Mathlib's notation for analytic smoothness, so endowment profiles are written `e`.)

Conventions:
- **Nonzero prices.** Demand functions are smooth, homogeneous and satisfy Walras' law on the
  nonzero price vectors of `ℝ^K_+` and the wealths `y ≥ 0`: these are exactly the pairs
  `(p, p ⬝ᵥ e n)` at which excess demand is evaluated with `p ≠ 0`. The zero price vector is
  excluded because a map homogeneous of degree `0` and continuous at the origin is constant
  (`x p y = x (t • p) (t * y)` tends to `x 0 0` as `t → 0`), and a constant cannot satisfy
  `p ⬝ᵥ x p y = y` at one price and two wealths; with it, no demand function would exist.
  Normalized prices are never zero, so the definition loses nothing. "Smooth" is `ContDiffOn ℝ ∞`
  on these sets, with derivatives taken within them.
- **Demands, and `Z` on the neighborhood.** The individual demand functions are defined on all
  nonzero prices and nonnegative wealths, and `Z` is used only at the points `(π e, e)`, which
  are required to lie in the neighborhood `N`. If the demands were only required near those
  points, the two notions would agree after shrinking `N`: blending a demand defined near them
  with the demand `(y / p ⬝ᵥ p) • p`, by a cut-off homogeneous of degree `0` in `(p, y)`, keeps
  homogeneity and Walras' law.
- **The rank condition.** `Z(·, e)` restricted to the price sphere has, at `p`, the derivative of
  `Z(·, e)` restricted to the tangent space `{v | v ⬝ᵥ p = 0}`; `priceTangent` is that space, and
  the derivative of `Z(·, e)` is taken within the nonzero prices of `ℝ^K_+`. As `Z` is
  homogeneous of degree `0` in `p`, its derivative vanishes on `p` itself.

The source's notion of a rationalizable demand function, derived from maximizing a smooth,
strongly quasi-concave utility, is not formalized here; Definition 1 does not use it.

## References

* P.-A. Chiappori, I. Ekeland, F. Kübler and H. M. Polemarchakis, *Testable implications of
  general equilibrium theory: a differentiable approach*, Journal of Mathematical Economics 40
  (2004), 105–119, Section 2.1 (pp. 108–109) and Definition 1 (p. 109).
  https://doi.org/10.1016/j.jmateco.2003.11.002
-/

@[expose] public section

namespace MathlibExt.Economics.EquilibriumManifold

open scoped ContDiff Topology
open MathlibExt.Economics.SecondWelfareTheorem (consumptionSet)

-- The nonzero price vectors of `ℝ^K_+`.
-- It has no docstring, and so no page of its own: the docstring of `IsRegularEquilibriumMap`
-- states it.
@[nolint docBlame]
def priceCone (ι : Type*) : Set (ι → ℝ) :=
  {p | p ∈ consumptionSet ι ∧ p ≠ 0}

-- The normalized prices `S^{K-1}_+`: the price vectors of `ℝ^K_+` with `p ⬝ᵥ p = 1`.
-- It has no docstring, and so no page of its own: the docstring of `IsRegularEquilibriumMap`
-- states it.
@[nolint docBlame]
def normalizedPrices (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | p ∈ consumptionSet ι ∧ p ⬝ᵥ p = 1}

-- The endowment profiles `ℝ^{KN}_+`: every individual's endowment lies in `ℝ^K_+`.
-- It has no docstring, and so no page of its own: the docstring of `IsRegularEquilibriumMap`
-- states it.
@[nolint docBlame]
def endowmentProfiles (I ι : Type*) : Set (I → ι → ℝ) :=
  {e | ∀ n, e n ∈ consumptionSet ι}

-- An individual demand function `x p y` of prices and wealth: smooth on the nonzero prices of
-- `ℝ^K_+` and the wealths `y ≥ 0`, homogeneous of degree `0` there, and satisfying Walras' law
-- `p ⬝ᵥ x p y = y` there.
-- It has no docstring, and so no page of its own: the docstring of `IsRegularEquilibriumMap`
-- states it.
@[nolint docBlame]
def IsDemandFunction {ι : Type*} [Fintype ι] (x : (ι → ℝ) → ℝ → ι → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun q : (ι → ℝ) × ℝ => x q.1 q.2) (priceCone ι ×ˢ Set.Ici 0) ∧
    (∀ p ∈ priceCone ι, ∀ y, 0 ≤ y → ∀ t : ℝ, 0 < t → x (t • p) (t * y) = x p y) ∧
    ∀ p ∈ priceCone ι, ∀ y, 0 ≤ y → p ⬝ᵥ x p y = y

-- Aggregate excess demand `Z(p, e) = ∑ n, (x n p (p ⬝ᵥ e n) - e n)` of the demand functions `x`
-- at prices `p` and endowment profile `e`.
-- It has no docstring, and so no page of its own: the docstring of `IsRegularEquilibriumMap`
-- states it.
@[nolint docBlame]
def excessDemand {ι I : Type*} [Fintype ι] [Fintype I] (x : I → (ι → ℝ) → ℝ → ι → ℝ)
    (p : ι → ℝ) (e : I → ι → ℝ) : ι → ℝ :=
  ∑ n, (x n p (p ⬝ᵥ e n) - e n)

-- The equilibrium manifold of the demand functions `x`: the normalized prices and endowment
-- profiles at which aggregate excess demand vanishes.
-- It has no docstring, and so no page of its own: the docstring of `IsRegularEquilibriumMap`
-- states it.
@[nolint docBlame]
def equilibriumManifold {ι I : Type*} [Fintype ι] [Fintype I]
    (x : I → (ι → ℝ) → ℝ → ι → ℝ) : Set ((ι → ℝ) × (I → ι → ℝ)) :=
  {q | q.1 ∈ normalizedPrices ι ∧ q.2 ∈ endowmentProfiles I ι ∧ excessDemand x q.1 q.2 = 0}

-- The tangent space `{v | v ⬝ᵥ p = 0}` of the price sphere at `p`.
-- It has no docstring, and so no page of its own: the docstring of `IsRegularEquilibriumMap`
-- states it.
@[nolint docBlame]
noncomputable def priceTangent {ι : Type*} [Fintype ι] (p : ι → ℝ) : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker (Real.dotL p).toLinearMap

/-- **Regular equilibrium map.** Consider an exchange economy with a finite set $\iota$ of $K$
commodities and a finite set $I$ of individuals. A demand function is a map $x(p, y)$ of prices
$p \in \mathbb{R}^K$ and wealth $y \in \mathbb{R}$ that, on the set of pairs with
$p \in \mathbb{R}^K_+$ nonzero and $y \ge 0$, is smooth ($C^\infty$, with derivatives within that
set), homogeneous of degree $0$ ($x(tp, ty) = x(p, y)$ for $t > 0$) and satisfies Walras' law
$p^\top x(p, y) = y$. For demand functions $x_n$, $n \in I$, the excess demand at prices $p$ and
endowments $\omega = (\omega_n)_{n \in I}$ is
$Z(p, \omega) = \sum_{n \in I} \bigl(x_n(p, p^\top \omega_n) - \omega_n\bigr)$. Let $S^{K-1}_+$
be the set of $p \in \mathbb{R}^K_+$ with $p^\top p = 1$; the equilibrium manifold of the $x_n$
is the set of $(p, \omega) \in S^{K-1}_+ \times (\mathbb{R}^K_+)^I$ with $Z(p, \omega) = 0$.

Let $\bar p \in \mathbb{R}^K$ and $\bar\omega \in (\mathbb{R}^K)^I$, let $N$ be a set of pairs of
prices and endowments, and let $N(\bar\omega)$ be the set of endowments of the points of $N$. A
map $\pi$ from endowments to prices is a regular equilibrium map over $N(\bar\omega)$ if $N$ is a
neighborhood of $(\bar p, \bar\omega)$ in $S^{K-1}_+ \times (\mathbb{R}^K_+)^I$ contained in that
set, $\pi$ is smooth on $N(\bar\omega)$, and there are demand functions $x_n$, $n \in I$, such
that $(\bar p, \bar\omega)$ lies on their equilibrium manifold and, for every
$\omega \in N(\bar\omega)$,
- $(\pi(\omega), \omega) \in N$,
- $Z(\pi(\omega), \omega) = 0$, and
- the derivative of $Z(\cdot, \omega)$ at $\pi(\omega)$, taken within the nonzero prices of
  $\mathbb{R}^K_+$ and restricted to the tangent space $\{v : v^\top \pi(\omega) = 0\}$ of the
  price sphere, has rank $K - 1$.

The requirement that $\pi$ take values in $S^{K-1}_+$ is part of the condition
$(\pi(\omega), \omega) \in N$.

Source: introduced here, for the regular equilibrium maps of P.-A. Chiappori, I. Ekeland,
F. Kübler and H. M. Polemarchakis, *Testable implications of general equilibrium theory: a
differentiable approach*, Journal of Mathematical Economics 40 (2004), Definition 1 (Section 2.2,
p. 109), which are stated there with demand and excess demand smooth on the closed orthant of
prices, the zero price vector included (Section 2.1, pp. 108–109: demand, excess demand, the
normalization $p^\top p = 1$, the tangent space of the price sphere and the equilibrium
manifold). -/
def IsRegularEquilibriumMap {ι I : Type*} [Fintype ι] [Fintype I] (p₀ : ι → ℝ)
    (e₀ : I → ι → ℝ) (N : Set ((ι → ℝ) × (I → ι → ℝ))) (π : (I → ι → ℝ) → ι → ℝ) : Prop :=
  N ⊆ normalizedPrices ι ×ˢ endowmentProfiles I ι ∧
    N ∈ 𝓝[normalizedPrices ι ×ˢ endowmentProfiles I ι] (p₀, e₀) ∧
    ContDiffOn ℝ ∞ π (Prod.snd '' N) ∧
    ∃ x : I → (ι → ℝ) → ℝ → ι → ℝ, (∀ n, IsDemandFunction (x n)) ∧
      (p₀, e₀) ∈ equilibriumManifold x ∧
      ∀ e ∈ Prod.snd '' N, (π e, e) ∈ N ∧ excessDemand x (π e) e = 0 ∧
        Module.finrank ℝ (LinearMap.range
          ((fderivWithin ℝ (fun p => excessDemand x p e) (priceCone ι) (π e)).toLinearMap ∘ₗ
            (priceTangent (π e)).subtype)) = Fintype.card ι - 1

end MathlibExt.Economics.EquilibriumManifold
