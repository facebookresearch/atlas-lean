/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Physiology.DynamicalCompensation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Equivariance implies dynamical compensation

This module states, as a wanted theorem, that a family of continuously differentiable state
transformations carrying the reference system's vector field, output map and initial state to
those of every parameter value certifies dynamical compensation of a parametrized initialized
family of input–output systems.

## Main statements

* `equivariance_implies_dynamical_compensation`: the statement above.

## References

* [E. D. Sontag, *Dynamic compensation, parameter identifiability, and equivariances*
  (open-access published version: Results, Equivariances, Definition 1 (Eqs (5a)–(5c)),
  Proposition 1 and the following discussion, and Proposition 2 (the converse under
  irreducibility and analyticity); Methods, Proof of Proposition 1)][sontag2017dynamic] (not
  read; unverified)
-/

public section

namespace WantedExt.Biology.EquivarianceDynamicalCompensationWanted

open Set WantedExt.Biology.DynamicalCompensationWanted

/-- **Equivariance implies dynamical compensation.** Let a parametrized initialized family
$\dot x = f(x, u, p)$, $y = h(x, u, p)$, $x(0) = \xi_p$ on $X \subseteq \mathbb R^n$ be as in
dynamical compensation, with unique solutions for every piecewise continuous input. Fix a
reference parameter, written $1 \in P$, and write $f(x, u) = f(x, u, 1)$, $h(x, u) = h(x, u, 1)$
and $\xi = \xi_1$. A family of maps $\rho_p : X \to X$ ($p \in P$), each continuously
differentiable on an open set containing $X$, is an **equivariance family** if, for all
$x \in X$, $u \in U$ and $p \in P$,

$$
f\bigl(\rho_p(x), u, p\bigr) = (\rho_p)_*(x)\, f(x, u), \qquad
h\bigl(\rho_p(x), u, p\bigr) = h(x, u), \qquad \rho_p(\xi) = \xi_p,
$$

where $(\rho_p)_*$ is the Jacobian matrix of $\rho_p$. If an equivariance family exists, the
family has dynamical compensation with respect to $p$ ($P$-invariance).

Here the family is main's `InitializedFamily` `S`, whose `flow` gives the unique solutions and
whose `initialState p` is $\xi_p$. The reference parameter $1$ is a point `one` of `S.P`, and the
equivariance family is a map `ρ` sending each parameter to a self-map of $\mathbb R^n$ that maps
`S.X` into itself. Each $\rho_p$ is assumed continuously differentiable on an open set containing
`S.X`, which the page does not list: the page asks only that the maps be differentiable. The
Jacobian at $x$ is the Fréchet derivative `fderiv ℝ (ρ p) x`. Dynamical compensation is main's
`dynamicalCompensation S`.

Source: as stated on the repository page `graph/roadmap/Biology/physiology/endocrine-feedback/`
`mathematical-homeostasis/dynamical-compensation/equivariance-implies-dynamical-compensation.md`,
which credits [E. D. Sontag, *Dynamic compensation, parameter identifiability, and equivariances*
(open-access published version: Results, Equivariances, Definition 1 (Eqs (5a)–(5c)),
Proposition 1 and the following discussion, and Proposition 2 (the converse under irreducibility
and analyticity); Methods, Proof of Proposition 1)][sontag2017dynamic] (not read;
unverified). -/
public theorem_wanted equivariance_implies_dynamical_compensation {n m q s : ℕ}
    (S : InitializedFamily n m q s) (one : Fin s → ℝ) (hone : one ∈ S.P)
    (ρ : (Fin s → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hρX : ∀ p ∈ S.P, MapsTo (ρ p) S.X S.X)
    (hρC1 : ∀ p ∈ S.P, ∃ V : Set (Fin n → ℝ), IsOpen V ∧ S.X ⊆ V ∧ ContDiffOn ℝ 1 (ρ p) V)
    (hf : ∀ x ∈ S.X, ∀ u ∈ S.U, ∀ p ∈ S.P,
      S.f (ρ p x) u p = fderiv ℝ (ρ p) x (S.f x u one))
    (hh : ∀ x ∈ S.X, ∀ u ∈ S.U, ∀ p ∈ S.P, S.h (ρ p x) u p = S.h x u one)
    (hξ : ∀ p ∈ S.P, ρ p (S.initialState one) = S.initialState p) :
    (dynamicalCompensation S).1

end WantedExt.Biology.EquivarianceDynamicalCompensationWanted
