/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ChemicalHamiltonian

/-!
# Hamilton–Jacobi characterization of the reaction rate equation

For the chemical Hamiltonian `H` of a mass-action network
(`Domains.Biology.Dynamics.ChemicalHamiltonian.chemicalHamiltonian`), the minimizer of a classical,
strictly convex solution `ψ(y, t)` of the Hamilton–Jacobi equation `∂ₜψ + H(∇ψ, y) = 0` moves
along the reaction rate equation `ẋ = ∇ₚ H(0, x)`, started at the minimizer of `ψ(·, 0)`, and the
minimum value is constant in time.

## References

* [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
  reactions from a Hamiltonian viewpoint* (Proposition 3.1 and Corollary 3.5)][gao2022macroscopic]
-/

@[expose] public section

open MathlibExt.Biology.Dynamics.ComplexBalanced Set

namespace Domains.Biology.Dynamics.ChemicalHamiltonian

/-- **Minimizers of Hamilton–Jacobi solutions follow the reaction rate equation.** Consider a
reaction network on a finite set $S$ of species with finitely many reactions $r$, reaction $r$
turning its source complex $y_r \in \mathbb{N}^S$ into its product complex $y'_r \in \mathbb{N}^S$,
with reaction vector $\nu_r = y'_r - y_r$ and rate constant $k_r \in \mathbb{R}$, mass-action fluxes
$\Phi_r(x) = k_r \prod_s x_s^{y_{r,s}}$, chemical Hamiltonian
$H(p, x) = \sum_r \Phi_r(x) (e^{\langle \nu_r, p \rangle} - 1)$ and mass-action vector field
$f(x) = \sum_r \Phi_r(x)\, \nu_r$, where $\mathbb{R}^S$ carries the Euclidean inner product. Let
$T \in \mathbb{R}$ and let $\psi : \mathbb{R}^S \times \mathbb{R} \to \mathbb{R}$ be twice
continuously differentiable, with $y \mapsto \psi(y, t)$ strictly convex for every $t \in [0, T]$,
solving the Hamilton–Jacobi equation $\partial_t \psi(y, t) + H(\nabla_y \psi(y, t), y) = 0$ for all
$y \in \mathbb{R}^S$ and $t \in [0, T]$, where $\partial_t$ is the partial derivative in $t$ and
$\nabla_y$ the gradient in $y$. Let $x : \mathbb{R} \to \mathbb{R}^S$ solve $\dot x(t) = f(x(t))$ on
$[0, T]$ (derivatives within $[0, T]$), with $x(0)$ a minimizer of $\psi(\cdot, 0)$. Then for every
$t \in [0, T]$, $x(t)$ is the unique minimizer of $\psi(\cdot, t)$ and
$\psi(x(t), t) = \psi(x(0), 0)$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* (Proposition 3.1(iii), pp. 19–20; Corollary 3.5,
p. 23)][gao2022macroscopic], which states it for the Hamiltonian (1.16) of reversible reactions and
the local classical solution of Proposition 3.1(i), whose initial value $\psi_0$ is smooth, strictly
convex, of linear growth and has minimum value $0$, so that $\psi(\vec x(t), t) = 0$. -/
theorem_wanted hamiltonJacobi_minimizer_follows_massActionField {S ρ : Type*} [Fintype S]
    [Fintype ρ] (N : ReactionNetwork S ρ) (k : ρ → ℝ) (ψ : EuclideanSpace ℝ S → ℝ → ℝ)
    (x : ℝ → S → ℝ) (T : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hconv : ∀ t ∈ Icc 0 T, StrictConvexOn ℝ univ fun y => ψ y t)
    (hHJ : ∀ y, ∀ t ∈ Icc 0 T,
      deriv (fun s => ψ y s) t + chemicalHamiltonian N k (gradient (fun z => ψ z t) y)
        (WithLp.ofLp y) = 0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (N.massActionField k (x t)) (Icc 0 T) t)
    (hmin : ∀ y, ψ (WithLp.toLp 2 (x 0)) 0 ≤ ψ y 0) :
    ∀ t ∈ Icc 0 T, (∀ y, y ≠ WithLp.toLp 2 (x t) → ψ (WithLp.toLp 2 (x t)) t < ψ y t) ∧
      ψ (WithLp.toLp 2 (x t)) t = ψ (WithLp.toLp 2 (x 0)) 0

end Domains.Biology.Dynamics.ChemicalHamiltonian
