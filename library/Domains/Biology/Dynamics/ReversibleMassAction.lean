/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DeficiencyZero.API
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedLaplacian
public import Mathlib.Data.Matrix.Mul

/-!
# Reversible mass-action networks: the matrices `Z` and `B`, net rates and thermodynamic equilibria

A reaction network `N : ReactionNetwork S ρ` (species `S`, reactions `ρ`) is read here as a
network of reversible reactions: reaction `j` is `src j ⇌ prod j`, with a forward rate
constant `kf j` and a reverse rate constant `kr j`. This file gives the vocabulary of
van der Schaft, Rao and Jayawardhana for such networks (§§2–3) (not read; unverified):

* `complexMatrix N`: the complex-stoichiometric matrix `Z`, whose column at a complex `y` is `y`;
* `incidenceMatrix N`: the incidence matrix `B` of the complex graph, with column `j` equal to
  `+1` at the product complex `prod j` and `-1` at the substrate complex `src j` (and, by this
  file's convention, the zero column when the two complexes coincide);
* `netRate N kf kr x`: the net mass-action rates
  `v j x = kf j * ∏ s, x s ^ src j s - kr j * ∏ s, x s ^ prod j s`, so that the dynamics is
  `ẋ = S v(x)` with `S` the stoichiometric matrix, whose column `j` is `prod j - src j`;
* `IsThermodynamicEquilibrium N kf kr x`: `x` is positive and `v(x) = 0` (detailed balance).

Each definition has a public unfolding lemma: `complexMatrix_apply`, `incidenceMatrix_def`,
`incidenceMatrix_apply`, `netRate_apply` and `isThermodynamicEquilibrium_iff`. The theorem
`transpose_incidenceMatrix_mul_diagonal_mul_transpose` states that `B diag(w) Bᵀ`, the weighted
Laplacian of the complex graph, is symmetric for all real weights `w`.

## Implementation notes

The complexes are those of `MathlibExt.Dynamics.PolynomialNetworks.Deficiency`
(`ReactionNetwork.complexes`, the vectors occurring as a substrate or a product), so distinct
complexes are distinct vectors, as in the source (§2.2) (not read; unverified). The incidence
matrix is `EndpointMapMultigraph.orientedIncidence` with first endpoint the product complex and
second endpoint the substrate complex, so `B * diagonal w * Bᵀ` is
`EndpointMapMultigraph.laplacian` of the complex graph with edge weights `w`, and its symmetry is
that of `EndpointMapMultigraph.laplacian_transpose`. The stoichiometric matrix `S` is not defined
here: it is `Matrix.of (stoich N)`, with `stoich` of `Domains.Biology.Dynamics.SiphonPersistence`.
The balanced reaction constants `κⱼ(x*)` of the source (§3.2.2, (19)) (not read; unverified) are
the forward mass-action rates at `x*`, `ReactionNetwork.rate kf xstar j`.

## References

* [A. van der Schaft, S. Rao and B. Jayawardhana, *On the mathematical structure of balanced
  chemical reaction networks governed by mass action kinetics* (§§2–3)][vanderschaft2011balanced]
  (not read; unverified)
-/

public section

open MathlibExt.Biology.Dynamics.ComplexBalanced
open scoped Matrix

namespace Domains.Biology.Dynamics.ReversibleMassAction

variable {S ρ : Type*}

/-- **Complex-stoichiometric matrix of a reaction network.** Consider a reaction network on a
set $\Sigma$ of species whose reactions $j \in R$ turn a substrate complex
$\mathrm{src}_j \in \mathbb N^\Sigma$ into a product complex $\mathrm{prod}_j \in \mathbb N^\Sigma$,
and let $C$ be the set of its complexes, the vectors that occur as a substrate or a product. The
complex-stoichiometric matrix $Z$ is the real $\Sigma \times C$ matrix whose column at a complex
$y$ is $y$ itself: $Z_{s y} = y_s$.

Source: [A. van der Schaft, S. Rao and B. Jayawardhana, *On the mathematical structure of balanced
chemical reaction networks governed by mass action kinetics* (§2.2)][vanderschaft2011balanced]
(not read; unverified). -/
def complexMatrix (N : ReactionNetwork S ρ) : Matrix S N.complexes ℝ :=
  Matrix.of fun s y => ((y : S → ℕ) s : ℝ)

-- Unfolding lemma for `complexMatrix`: the entry at a species `s` and a complex `y` is `y s`.
@[simp]
theorem complexMatrix_apply (N : ReactionNetwork S ρ) (s : S) (y : N.complexes) :
    complexMatrix N s y = ((y : S → ℕ) s : ℝ) := by
  rw [complexMatrix, Matrix.of_apply]

/-- **Incidence matrix of the complex graph.** Consider a reaction network on a set $\Sigma$ of
species whose reactions $j \in R$ go from a substrate complex $\mathrm{src}_j \in \mathbb N^\Sigma$
to a product complex $\mathrm{prod}_j \in \mathbb N^\Sigma$, and let $C$ be the set of its
complexes, the vectors that occur as a substrate or a product. The complex graph has vertex set
$C$ and one directed edge $\mathrm{src}_j \to \mathrm{prod}_j$ for each reaction $j$. Its
incidence matrix $B$ is the real $C \times R$ matrix with
$B_{y j} = [y = \mathrm{prod}_j] - [y = \mathrm{src}_j]$, where $[P]$ is $1$ if $P$ holds and $0$
otherwise: column $j$ is $+1$ at the product complex, $-1$ at the substrate complex and $0$
elsewhere, and it is the zero column when the two complexes coincide.

Source: introduced here, for the incidence matrix of the complex graph of [A. van der Schaft,
S. Rao and B. Jayawardhana, *On the mathematical structure of balanced chemical reaction networks
governed by mass action kinetics* (§2.2)][vanderschaft2011balanced] (not read; unverified), which
is defined there for reactions whose substrate and product complexes differ
(not read; unverified). -/
def incidenceMatrix (N : ReactionNetwork S ρ) [DecidableEq N.complexes] :
    Matrix N.complexes ρ ℝ :=
  EndpointMapMultigraph.orientedIncidence
    (fun j => ⟨N.prod j, ReactionNetwork.prod_mem_complexes (N := N) j⟩)
    (fun j => ⟨N.src j, ReactionNetwork.src_mem_complexes (N := N) j⟩)

-- Unfolding lemma for `incidenceMatrix`: it is the oriented incidence matrix of the multigraph on
-- the complexes with one edge from `src j` to `prod j` for each reaction `j`.
theorem incidenceMatrix_def (N : ReactionNetwork S ρ) [DecidableEq N.complexes] :
    incidenceMatrix N = EndpointMapMultigraph.orientedIncidence
      (fun j => ⟨N.prod j, ReactionNetwork.prod_mem_complexes (N := N) j⟩)
      (fun j => ⟨N.src j, ReactionNetwork.src_mem_complexes (N := N) j⟩) := by
  rw [incidenceMatrix]

/-- **The weighted Laplacian of the complex graph is symmetric.** Consider a reaction network on a
set $\Sigma$ of species with finitely many reactions $j \in R$, each going from a substrate complex
$\mathrm{src}_j \in \mathbb N^\Sigma$ to a product complex $\mathrm{prod}_j \in \mathbb N^\Sigma$,
let $C$ be the set of its complexes, and let $B$ be the $C \times R$ incidence matrix of its
complex graph, whose column $j$ is $+1$ at $\mathrm{prod}_j$, $-1$ at $\mathrm{src}_j$ and $0$ at
the other complexes (the zero column if $\mathrm{src}_j = \mathrm{prod}_j$). For all real weights
$w_j$ on the reactions, the weighted Laplacian $L = B \, \mathrm{diag}(w) \, B^\top$ of the complex
graph is symmetric: $L^\top = L$.

Source: [A. van der Schaft, S. Rao and B. Jayawardhana, *On the mathematical structure of balanced
chemical reaction networks governed by mass action kinetics* (§3.2.2)][vanderschaft2011balanced]
(not read; unverified), which states it for the weights $w_j = \kappa_j(x^*)$; the statement for
all real weights is derived here. -/
theorem transpose_incidenceMatrix_mul_diagonal_mul_transpose [Fintype ρ] [DecidableEq ρ]
    (N : ReactionNetwork S ρ) [DecidableEq N.complexes] (w : ρ → ℝ) :
    (incidenceMatrix N * Matrix.diagonal w * (incidenceMatrix N)ᵀ)ᵀ =
      incidenceMatrix N * Matrix.diagonal w * (incidenceMatrix N)ᵀ := by
  -- `B diag(w) Bᵀ` is main's weighted Laplacian of the complex graph, which is symmetric.
  rw [incidenceMatrix_def]
  exact EndpointMapMultigraph.laplacian_transpose _ _ w

-- Unfolding lemma for `incidenceMatrix`: the entry at a complex `y` and a reaction `j` is
-- `[y = prod j] - [y = src j]`.
@[simp]
theorem incidenceMatrix_apply (N : ReactionNetwork S ρ) [DecidableEq N.complexes]
    (y : N.complexes) (j : ρ) :
    incidenceMatrix N y j =
      (if (⟨N.prod j, ReactionNetwork.prod_mem_complexes (N := N) j⟩ : N.complexes) = y then 1
        else 0) -
      (if (⟨N.src j, ReactionNetwork.src_mem_complexes (N := N) j⟩ : N.complexes) = y then 1
        else 0) := by
  rw [incidenceMatrix, EndpointMapMultigraph.orientedIncidence_apply]

/-- **Net mass-action rates of a reversible reaction network.** Consider a reaction network on a
finite set $\Sigma$ of species whose reactions $j \in R$ are read as reversible reactions
$\mathrm{src}_j \rightleftharpoons \mathrm{prod}_j$ between complexes
$\mathrm{src}_j, \mathrm{prod}_j \in \mathbb N^\Sigma$, with forward rate constants
$k^{\mathrm{forw}}_j$ and reverse rate constants $k^{\mathrm{rev}}_j$. Write
$x^y = \prod_{s \in \Sigma} x_s^{y_s}$ for $x \in \mathbb R^\Sigma$ and $y \in \mathbb N^\Sigma$,
with natural-number powers, so that $x_s^0 = 1$ also when $x_s = 0$. The net mass-action rate of
reaction $j$ at concentrations $x$ is

$$v_j(x) = k^{\mathrm{forw}}_j \, x^{\mathrm{src}_j} - k^{\mathrm{rev}}_j \, x^{\mathrm{prod}_j}.$$

It is defined for all real rate constants and concentrations.

Source: introduced here, for the net mass-action rates of [A. van der Schaft, S. Rao and
B. Jayawardhana, *On the mathematical structure of balanced chemical reaction networks governed by
mass action kinetics* (§3.1, (7))][vanderschaft2011balanced] (not read; unverified), which are
defined there for nonnegative rate constants, not both zero for any reaction, and nonnegative
concentrations (§2.1) (not read; unverified). -/
noncomputable def netRate [Fintype S] (N : ReactionNetwork S ρ) (kf kr : ρ → ℝ) (x : S → ℝ) :
    ρ → ℝ :=
  fun j => kf j * ∏ s, x s ^ N.src j s - kr j * ∏ s, x s ^ N.prod j s

-- Unfolding lemma for `netRate`: `v j x = kf j * x ^ src j - kr j * x ^ prod j`.
@[simp]
theorem netRate_apply [Fintype S] (N : ReactionNetwork S ρ) (kf kr : ρ → ℝ) (x : S → ℝ) (j : ρ) :
    netRate N kf kr x j = kf j * ∏ s, x s ^ N.src j s - kr j * ∏ s, x s ^ N.prod j s := by
  rw [netRate]

/-- **Thermodynamic equilibrium of a reversible mass-action network.** Consider a reaction network
on a finite set $\Sigma$ of species whose reactions $j \in R$ are read as reversible reactions
$\mathrm{src}_j \rightleftharpoons \mathrm{prod}_j$ between complexes
$\mathrm{src}_j, \mathrm{prod}_j \in \mathbb N^\Sigma$, with forward rate constants
$k^{\mathrm{forw}}_j$ and reverse rate constants $k^{\mathrm{rev}}_j$, and write
$x^y = \prod_{s \in \Sigma} x_s^{y_s}$. A concentration vector $x^* \in \mathbb R^\Sigma$ is a
thermodynamic equilibrium when all its coordinates are positive and the net mass-action rate
$k^{\mathrm{forw}}_j (x^*)^{\mathrm{src}_j} - k^{\mathrm{rev}}_j (x^*)^{\mathrm{prod}_j}$ of every
reaction $j$ vanishes (detailed balance). It is defined for all real rate constants.

Source: introduced here, for the thermodynamic equilibria of [A. van der Schaft, S. Rao and
B. Jayawardhana, *On the mathematical structure of balanced chemical reaction networks governed by
mass action kinetics* (Definition 3.1)][vanderschaft2011balanced] (not read; unverified), which
are defined there for nonnegative rate constants, not both zero for any reaction (§3.1)
(not read; unverified). -/
def IsThermodynamicEquilibrium [Fintype S] (N : ReactionNetwork S ρ) (kf kr : ρ → ℝ)
    (x : S → ℝ) : Prop :=
  (∀ s, 0 < x s) ∧ netRate N kf kr x = 0

-- Unfolding lemma for `IsThermodynamicEquilibrium`: `x` is positive and
-- `kf j * x ^ src j = kr j * x ^ prod j` for every reaction `j`.
theorem isThermodynamicEquilibrium_iff [Fintype S] (N : ReactionNetwork S ρ) (kf kr : ρ → ℝ)
    (x : S → ℝ) :
    IsThermodynamicEquilibrium N kf kr x ↔
      (∀ s, 0 < x s) ∧ ∀ j, kf j * ∏ s, x s ^ N.src j s = kr j * ∏ s, x s ^ N.prod j s := by
  simp only [IsThermodynamicEquilibrium, funext_iff, netRate_apply, Pi.zero_apply, sub_eq_zero]

end Domains.Biology.Dynamics.ReversibleMassAction
