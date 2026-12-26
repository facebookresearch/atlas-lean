/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Steady-state graphs of reaction-network ODE models

An ODE model $\dot x = S\,F(x, p)$ of a biochemical network has states $x \in \mathbb R^\iota$,
a stoichiometry matrix $S \in \mathbb R^{\iota \times \rho}$ (one column per flux) and fluxes
$F_l(x, p) = k_l\,G_l(x, q)$, each the product of a flux parameter $k_l$ with a function $G_l$ of
the states and of the additional parameters $q$. Suppose that on nonnegative states each
steady-state equation $f_i(x) = 0$, where $f(x) = S\,F(x, p)$, can be written as
$x_i = \mathrm{in}_i(x)/\mathrm{out}_i(x)$ with $\mathrm{in}_i \ge 0$ and $\mathrm{out}_i > 0$
(every out-flux of $x_i$ carries the factor $x_i$). The states on which the right-hand side
depends are the heads of $x_i$, and the steady-state graph has an edge $x_j \to x_i$ for every
head $x_j$ of $x_i$. For finitely many states whose steady-state graph has no directed cycle
(self-loops included), substituting along the graph gives an explicit nonnegative steady state.
A cycle can be broken in two ways. A state $x_c$ of the cycle can be taken as a free parameter,
with its equation dropped and its edges removed: at a point where the other equations hold and a
conserved quantity of the dynamics is differentiable with a nonzero partial derivative in $x_c$
(for a linear conserved quantity $w \cdot x$ from the stoichiometry, $w_c \ne 0$), the dropped
equation holds too. And, for a state $x_i$ on the cycle and a flux $l$, at every state $x$ with
$S_{il}\,G_l(x, q) \ne 0$ the equation $f_i(x) = 0$ can be solved for the flux parameter $k_l$.

## Main definitions

* `fluxField`: the vector field $S\,F(x, p)$ with $F_l = k_l\,G_l(x, q)$, for finitely many
  fluxes.
* `SteadyStateForm`: functions $\mathrm{in}_i$, $\mathrm{out}_i$ and head sets $h(x_i)$ with
  $f_i(x) = \mathrm{in}_i(x) - x_i\,\mathrm{out}_i(x)$, $\mathrm{in}_i(x) \ge 0$ and
  $\mathrm{out}_i(x) > 0$ on nonnegative states, where $\mathrm{in}_i$ and $\mathrm{out}_i$
  depend on nonnegative states only through the coordinates in $h(x_i)$.
* `SteadyStateForm.graph`: the steady-state graph, an edge $x_j \to x_i$ when $j \in h(x_i)$.
* `SteadyStateForm.steadyState`: for finitely many states and an acyclic steady-state graph,
  the state defined by recursion along the graph.
* `SteadyStateForm.graphWithout`: the steady-state graph with the edges of a set $P$ of states
  removed.
* `SteadyStateForm.steadyStateWith`: for finitely many states, values of the states in $P$ and an
  acyclic steady-state graph without the edges of $P$, the state defined by recursion along it.
* `writtenTerms`: the written terms of the steady-state equations, the pairs $(i, l)$ with
  $S_{il} \ne 0$; the term of $(i, l)$ is $S_{il}\,k_l\,G_l(x, q)$.
* `FluxParamOccurs`: changing $k_l$ alone changes $f_i$ at some nonnegative state.

## Main results

* `SteadyStateForm.headValue_spec`: for a steady-state form and a nonnegative state $x$, the
  value $\mathrm{in}_i(x)/\mathrm{out}_i(x)$ is nonnegative and depends, among nonnegative states,
  only on the coordinates in $h(x_i)$; when $i \notin h(x_i)$, writing it in place of $x_i$
  solves the $i$-th steady-state equation (its denominator $\mathrm{out}_i(x)$ is positive); and
  for every state, $f_i(x) = 0$ holds exactly when $x_i = \mathrm{in}_i(x)/\mathrm{out}_i(x)$.
* `SteadyStateForm.steadyState_spec`: for finitely many states and a steady-state graph with no
  directed cycle (self-loops included), the recursively defined state is nonnegative, satisfies
  $x_i = \mathrm{in}_i(x)/\mathrm{out}_i(x)$ for every $i$, and is a zero of the vector field.
* `SteadyStateForm.steadyStateWith_spec`: for finitely many states and a set $P$ of states with
  nonnegative values, if the steady-state graph without the edges of $P$ has no directed cycle,
  the recursively defined state is nonnegative, takes the given values on $P$ and satisfies the
  steady-state equations of the states outside $P$.
* `SteadyStateForm.steadyStateWith_conserved`: for finitely many states, one state $x_c$ with a
  nonnegative value, a steady-state graph without the edges of $x_c$ that has no directed cycle,
  and a conserved quantity $\Phi$ of $\dot x = f(x)$ that is differentiable at the recursively
  defined state with a nonzero partial derivative in $x_c$ there, that state is a nonnegative
  steady state.
* `eq_zero_of_fderiv_apply_eq_zero`: for a conserved quantity $\Phi$ of $\dot x = f(x)$ and a
  point $x$ where $\Phi$ is differentiable with a nonzero partial derivative in $x_c$, the
  steady-state equations of the states other than $x_c$ imply the $c$-th one at $x$.
* `finrank_ker_transpose_mulVecLin_eq`: for finitely many states and fluxes, the vectors $w$ with
  $w^{\mathsf T} S = 0$ form a space of dimension $N - \operatorname{rank} S$, and each gives a
  linear conserved quantity $w \cdot x$ of every flux model with stoichiometry matrix $S$.
* `fluxField_apply_eq_sum_writtenTerms`: for finitely many states and fluxes, $f_i(x)$ is the sum
  of the written terms of the $i$-th equation.
* `mem_writtenTerms_iff_and_card`: for finitely many states and fluxes, $k_l$ is written in the
  $i$-th steady-state equation exactly when $S_{il} \ne 0$, and the number of written terms in
  which $k_l$ is written is the number of nonzero entries of column $l$ of $S$.
* `fluxParamOccurs_iff_and_card`: for finitely many states and fluxes and a flux $l$ with
  $G_l(x, q) \ne 0$ at some nonnegative state $x$, the $i$-th steady-state equation changes with
  $k_l$ exactly when $S_{il} \ne 0$, and the number of equations that change with $k_l$ is the
  number of nonzero entries of column $l$ of $S$.
* `fluxField_update_apply_eq_of_single_entry`: for finitely many states and fluxes and a column
  $l$ of $S$ whose only nonzero entry can be $S_{il}$, every other steady-state equation is
  unchanged when $k_l$ is replaced by any function of the state.
* `fluxField_update_steadyStateWith_eq_zero`: for such a column, a steady-state form, a state
  $x_i$ with a nonnegative value, a steady-state graph without the edges of $x_i$ that has no
  directed cycle, and $S_{il}\,G_l(x, q) \ne 0$ at the recursively defined state $x$, replacing
  $k_l$ by $-\frac{1}{S_{il} G_l(x, q)} \sum_{j \ne l} S_{ij} k_j G_j(x, q)$ makes $x$ a steady
  state.
* `fluxField_apply_eq_zero_iff`: for finitely many fluxes and $S_{il}\,G_l(x, q) \ne 0$, the
  $i$-th steady-state equation holds at $x$ exactly when
  $k_l = -\frac{1}{S_{il} G_l(x, q)} \sum_{j \ne l} S_{ij} k_j G_j(x, q)$.
* `exists_onlySign_and_split_nonneg`: for finitely many fluxes, $k \ge 0$ and $G(x, q) \ge 0$, if
  $\min(\mu_i, \nu_i) = 1$ for the numbers $\mu_i$, $\nu_i$ of fluxes with $S_{ij} > 0$ and with
  $S_{ij} < 0$, then some flux is the only one of its sign in row $i$ of $S$, and for every such
  flux the right-hand side above, with $1/0$ read as $0$, is nonnegative.
* `fluxField_eq_zero_of_vecMul_eq_zero`: for finitely many states and fluxes, if
  $w^{\mathsf T} S = 0$ and $w_c \ne 0$, then the steady-state equations of all states other
  than $x_c$ imply the $c$-th one.

## Implementation notes

The model is kept abstract: the results on steady-state forms hold for any vector field with a
steady-state form, and the results on flux parameters for any real matrix $S$ and any real
functions $G_l$. The heads of a state are any set of coordinates through which
$\mathrm{in}_i$ and $\mathrm{out}_i$ depend on nonnegative states; the states that occur in the
formulas for $\mathrm{in}_i$ and $\mathrm{out}_i$ are one such set. Acyclicity is MathlibExt's
`Digraph.IsAcyclic` (no vertex reaches itself by a directed walk of positive length; a self-loop
is a cycle). The recursion of `SteadyStateForm.steadyStateWith` is `WellFounded.fix` along the
steady-state graph without the edges of the free parameters $P$, through
`Digraph.isAcyclic_iff_wellFounded`, and `SteadyStateForm.steadyState` is its case
$P = \varnothing$.

A flux parameter is counted in two ways. `writtenTerms` records where $k_l$ is written: in the
term $S_{il}\,k_l\,G_l(x, q)$ of the $i$-th equation whenever $S_{il} \ne 0$, whatever the values
of $G_l$. `FluxParamOccurs` records where the value of $f_i$ depends on $k_l$, which also needs
$G_l(\cdot, q)$ to be nonzero at some nonnegative state.

A conserved quantity of $\dot x = f(x)$ is taken in the infinitesimal sense: a function $\Phi$ on
$\mathbb R^\iota$ whose derivative in the direction $f(y)$ vanishes at every point $y$ where
$\Phi$ is differentiable (Mathlib's `fderiv`, which is zero at the other points).

The number $N - \operatorname{rank} S$ of independent linear conserved quantities $w \cdot x$
with $w^{\mathsf T} S = 0$ is the dimension of the left null space of $S$; for matrices indexed
by `Fin m` and `Fin r` with $m, r \ge 1$ this is part of MathlibExt's
`MathlibExt.LinearAlgebra.Matrix.FourSubspaces.stoichiometricFourSubspace_conservationPools`.

## References

* [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for parameter
  estimation in non-linear ordinary differential equation models*
  (§2.1–§2.3, §2.5) (not read; unverified)][rosenblatt2016customized]
-/

public section

namespace Domains.Biology.Dynamics.SteadyStateGraphs

open Finset Matrix

variable {ι ρ Q : Type*}

/-- **Vector field of a flux model.** Let $\iota$ index the states and $\rho$ finitely many
fluxes, let $S \in \mathbb R^{\iota \times \rho}$ be a real matrix (the stoichiometry matrix),
$k \in \mathbb R^\rho$ a vector of flux parameters and, for each flux $l$, $G_l(x, q)$ a real
number depending on the state $x \in \mathbb R^\iota$ and on a fixed value $q$ of the additional
parameters. The vector field of the model $\dot x = S\,F(x, p)$ with fluxes
$F_l(x, p) = k_l\,G_l(x, q)$ and $p = (k, q)$ is the map $x \mapsto S\,F(x, p)$, whose $i$-th
component is $\sum_{l \in \rho} S_{il}\,k_l\,G_l(x, q)$.

Source: introduced here, for the model of [M. Rosenblatt, J. Timmer and D. Kaschek,
*Customized steady-state constraints for parameter estimation in non-linear ordinary differential
equation models* (§2.1, Eqs. (3)–(4)) (not read; unverified)][rosenblatt2016customized], which is
stated there for a stoichiometry matrix with one column per flux and fluxes that are rational
functions of the states and parameters (§2.1, after Eq. (3)) (not read; unverified), with
nonnegative parameters (§1, after Eq. (1)) (not read; unverified). -/
def fluxField [Fintype ρ] (S : Matrix ι ρ ℝ) (k : ρ → ℝ) (G : ρ → (ι → ℝ) → Q → ℝ) (q : Q)
    (x : ι → ℝ) : ι → ℝ :=
  S *ᵥ fun l => k l * G l x q

/-- **Components of the vector field of a flux model.** Let $\iota$ index the states and $\rho$
finitely many fluxes, let $S \in \mathbb R^{\iota \times \rho}$ be a real matrix,
$k \in \mathbb R^\rho$ a vector of flux parameters and, for each flux $l$, $G_l(x, q)$ a real
number depending on the state $x \in \mathbb R^\iota$ and on a fixed value $q$ of the additional
parameters. For every $x \in \mathbb R^\iota$ and every state $i$, the $i$-th component of the
vector field $S\,F(x, p)$ of $\dot x = S\,F(x, p)$, with fluxes $F_l = k_l\,G_l(x, q)$ and
$p = (k, q)$, is $\sum_{l \in \rho} S_{il}\,k_l\,G_l(x, q)$.

Source: corollary of Mathlib's `Matrix.mulVec_apply_eq_sum`, for the model of
[M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for parameter
estimation in non-linear ordinary differential equation models* (§2.1, Eqs. (3)–(4))
(not read; unverified)][rosenblatt2016customized]. -/
theorem fluxField_apply [Fintype ρ] (S : Matrix ι ρ ℝ) (k : ρ → ℝ) (G : ρ → (ι → ℝ) → Q → ℝ)
    (q : Q) (x : ι → ℝ) (i : ι) :
    fluxField S k G q x i = ∑ l, S i l * (k l * G l x q) :=
  Matrix.mulVec_apply_eq_sum S (fun l => k l * G l x q) i

/-- **A conserved quantity makes one steady-state equation redundant.** Let $\iota$ index the
states and let $f \colon \mathbb R^\iota \to \mathbb R^\iota$ be a vector field, the right-hand side
of $\dot x = f(x)$. Let $\Phi \colon \mathbb R^\iota \to \mathbb R$ be a conserved
quantity of $\dot x = f(x)$ in the infinitesimal sense: at every point $y$ where $\Phi$ is
differentiable, its derivative in the direction $f(y)$ vanishes. Let $x \in \mathbb R^\iota$ and
$c \in \iota$ be such that $\Phi$ is differentiable at $x$ with a nonzero partial derivative
$\partial \Phi / \partial x_c$ at $x$. If $f_i(x) = 0$ for every $i \ne c$, then $f_c(x) = 0$ as
well. The nonzero partial derivative is the precise form, at the point $x$, of $\Phi$ involving
$x_c$; for a linear conserved quantity $w \cdot x$ it reads $w_c \ne 0$.

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2, Definition 5 and
the paragraph after it) (not read; unverified)][rosenblatt2016customized], which states there
that each conserved quantity lowers by one the count of independent steady-state equations and
that the equation of a state occurring in it can be dropped (§2.2, Definition 5 and the paragraph
after it) (not read; unverified); the form for a differentiable conserved quantity, at a point
where its partial derivative in $x_c$ is nonzero, is derived here. -/
theorem eq_zero_of_fderiv_apply_eq_zero [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ}
    {Φ : (ι → ℝ) → ℝ} (hΦ : ∀ y, fderiv ℝ Φ y (f y) = 0) {x : ι → ℝ} {c : ι}
    (hc : fderiv ℝ Φ x (Pi.single c 1) ≠ 0) (h : ∀ i, i ≠ c → f x i = 0) : f x = 0 := by
  have hfx : f x = f x c • Pi.single c 1 := by
    funext i
    by_cases hi : i = c
    · rw [hi, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, h i hi]
  have h0 := hΦ x
  rw [hfx, map_smul, smul_eq_mul] at h0
  have hc0 : f x c = 0 := (mul_eq_zero.mp h0).resolve_right hc
  rw [hfx, hc0, zero_smul]

/-- **Steady-state form of a vector field.** Let $\iota$ index the states and let
$f \colon \mathbb R^\iota \to \mathbb R^\iota$ be a vector field, the right-hand side of
$\dot x = f(x)$ (for a reaction-network model with stoichiometry matrix $S$ and flux vector
$F(x, p)$ at the parameters $p$, $f(x) = S\,F(x, p)$). A steady-state form of $f$ consists of
real functions $\mathrm{in}_i$ and $\mathrm{out}_i$ on $\mathbb R^\iota$ and a set
$h(x_i) \subseteq \iota$ of states, the heads of $x_i$, for each state $i$, such that for every
state $x$ whose coordinates are all nonnegative and every state $i$:

- $f_i(x) = \mathrm{in}_i(x) - x_i\,\mathrm{out}_i(x)$, with $\mathrm{in}_i(x) \ge 0$ and
  $\mathrm{out}_i(x) > 0$;
- $\mathrm{in}_i$ and $\mathrm{out}_i$ take the same values at $x$ and at every other state with
  nonnegative coordinates that agrees with $x$ on the coordinates in $h(x_i)$.

A state may be one of its own heads.

Source: introduced here, for the rewritten steady-state equations and the heads of
[M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for parameter
estimation in non-linear ordinary differential equation models* (§2.1, Eqs. (5)–(6) and
Definition 1) (not read; unverified)][rosenblatt2016customized], which are written there for flux
models whose out-fluxes are each at least linear in their state, with the heads of $x_i$ the
states that occur in the right-hand side of Eq. (6) (§2.1, before Eq. (5) and Definition 1)
(not read; unverified). -/
structure SteadyStateForm (f : (ι → ℝ) → ι → ℝ) where
  /-- The in-flux term $\mathrm{in}_i(x)$ of the state $i$ at the point $x$. -/
  inFlux : ι → (ι → ℝ) → ℝ
  /-- The coefficient $\mathrm{out}_i(x)$ of $x_i$ in the out-flux term of the state $i$ at the
  point $x$. -/
  outRate : ι → (ι → ℝ) → ℝ
  /-- The set $h(x_i)$ of heads of state $i$. -/
  heads : ι → Set ι
  field_eq : ∀ x, 0 ≤ x → ∀ i, f x i = inFlux i x - x i * outRate i x
  inFlux_nonneg : ∀ x, 0 ≤ x → ∀ i, 0 ≤ inFlux i x
  outRate_pos : ∀ x, 0 ≤ x → ∀ i, 0 < outRate i x
  inFlux_congr : ∀ i x y, 0 ≤ x → 0 ≤ y → (∀ j ∈ heads i, x j = y j) → inFlux i x = inFlux i y
  outRate_congr : ∀ i x y, 0 ≤ x → 0 ≤ y → (∀ j ∈ heads i, x j = y j) →
    outRate i x = outRate i y

namespace SteadyStateForm

variable {f : (ι → ℝ) → ι → ℝ} (F : SteadyStateForm f)

/-- **Steady-state graph.** Let $f$ be a vector field on $\mathbb R^\iota$ with a steady-state
form: real functions $\mathrm{in}_i$, $\mathrm{out}_i$ and head sets $h(x_i) \subseteq \iota$ such
that at every state $x$ with nonnegative coordinates
$f_i(x) = \mathrm{in}_i(x) - x_i\,\mathrm{out}_i(x)$, $\mathrm{in}_i(x) \ge 0$ and
$\mathrm{out}_i(x) > 0$, where $\mathrm{in}_i$ and $\mathrm{out}_i$ depend on such states only
through the coordinates in $h(x_i)$. The steady-state graph is the directed graph on the states
$\iota$ with an edge from $x_j$ to $x_i$ exactly when $j \in h(x_i)$; a state that is its own
head carries a self-loop.

Source: introduced here, for the steady-state graph of [M. Rosenblatt, J. Timmer and
D. Kaschek, *Customized steady-state constraints for parameter estimation in non-linear ordinary
differential equation models* (§2.1, Definition 2)
(not read; unverified)][rosenblatt2016customized], which is defined there through its adjacency
matrix, for the heads of Definition 1 (§2.1, Definitions 1–2) (not read; unverified). -/
def graph : Digraph ι where
  Adj j i := j ∈ F.heads i

-- Unfolding lemma for importers: the edges of the steady-state graph.
@[simp]
theorem graph_adj {i j : ι} : F.graph.Adj j i ↔ j ∈ F.heads i :=
  Iff.rfl

/-- **Steady-state graph without the edges of some states.** Let $f$ be a vector field on
$\mathbb R^\iota$ with a steady-state form: real functions $\mathrm{in}_i$, $\mathrm{out}_i$ and
head sets $h(x_i) \subseteq \iota$ such that at every state $x$ with nonnegative coordinates
$f_i(x) = \mathrm{in}_i(x) - x_i\,\mathrm{out}_i(x)$, $\mathrm{in}_i(x) \ge 0$ and
$\mathrm{out}_i(x) > 0$, where $\mathrm{in}_i$ and $\mathrm{out}_i$ depend on such states only
through the coordinates in $h(x_i)$. Let $P \subseteq \iota$ be a set of states. This is the
directed graph on $\iota$ with an edge from $x_j$ to $x_i$ exactly when $j \in h(x_i)$,
$i \notin P$ and $j \notin P$: the steady-state graph with every edge into or out of a state of
$P$ removed.

Source: introduced here, for the removal of the edges of a state taken as a free parameter in
[M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for parameter
estimation in non-linear ordinary differential equation models* (§2.2, after Definition 5)
(not read; unverified)][rosenblatt2016customized]. -/
def graphWithout (P : Set ι) : Digraph ι where
  Adj j i := j ∈ F.heads i ∧ i ∉ P ∧ j ∉ P

-- Unfolding lemma for importers: the edges of the steady-state graph without the edges of the
-- states of `P`.
@[simp]
theorem graphWithout_adj {P : Set ι} {i j : ι} :
    (F.graphWithout P).Adj j i ↔ j ∈ F.heads i ∧ i ∉ P ∧ j ∉ P :=
  Iff.rfl

open Classical in
/-- **Recursive steady state with free parameters.** Let $\iota$ be a finite set of states and
$f$ a vector field on $\mathbb R^\iota$ with a steady-state form: real functions
$\mathrm{in}_i$, $\mathrm{out}_i$ and head sets $h(x_i) \subseteq \iota$ such that at every state
$x$ with nonnegative coordinates $f_i(x) = \mathrm{in}_i(x) - x_i\,\mathrm{out}_i(x)$,
$\mathrm{in}_i(x) \ge 0$ and $\mathrm{out}_i(x) > 0$, where $\mathrm{in}_i$ and $\mathrm{out}_i$
depend on such states only through the coordinates in $h(x_i)$. Let $P \subseteq \iota$ be a set
of states with values $a_j \in \mathbb R$ ($j \in P$), and suppose the steady-state graph without
the edges of the states of $P$ (an edge $x_j \to x_i$ whenever $j \in h(x_i)$, $i \notin P$ and
$j \notin P$) has no directed cycle, a self-loop counting as a cycle. This is the state $x^*$
defined by recursion along that graph: $x^*_j = a_j$ for $j \in P$, and
$x^*_i = \mathrm{in}_i(y)/\mathrm{out}_i(y)$ for $i \notin P$, where $y_j = x^*_j$ for
$j \in h(x_i)$ and $y_j = 0$ for the other states $j$, with a quotient whose denominator is $0$
read as $0$.

Source: introduced here, for the states taken as free parameters and the substitution along the
graph in [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2, proof of
Proposition 2 and the paragraphs after Definition 5)
(not read; unverified)][rosenblatt2016customized]. -/
noncomputable def steadyStateWith [Finite ι] (P : Set ι) (a : ι → ℝ)
    (h : (F.graphWithout P).IsAcyclic) : ι → ℝ :=
  (Digraph.isAcyclic_iff_wellFounded.mp h).fix fun i rec =>
    if hi : i ∈ P then a i else
      F.inFlux i (fun j => if hj : j ∈ F.heads i then
          (if hjP : j ∈ P then a j else rec j ⟨hj, hi, hjP⟩) else 0) /
        F.outRate i (fun j => if hj : j ∈ F.heads i then
          (if hjP : j ∈ P then a j else rec j ⟨hj, hi, hjP⟩) else 0)

open Classical in
/-- **Recursive steady state of an acyclic steady-state graph.** Let $\iota$ be a finite set of
states and $f$ a vector field on $\mathbb R^\iota$ with a steady-state form: real functions
$\mathrm{in}_i$, $\mathrm{out}_i$ and head sets $h(x_i) \subseteq \iota$ such that at every state
$x$ with nonnegative coordinates $f_i(x) = \mathrm{in}_i(x) - x_i\,\mathrm{out}_i(x)$,
$\mathrm{in}_i(x) \ge 0$ and $\mathrm{out}_i(x) > 0$, where $\mathrm{in}_i$ and $\mathrm{out}_i$
depend on such states only through the coordinates in $h(x_i)$. Suppose the steady-state graph,
with an edge $x_j \to x_i$ whenever $j \in h(x_i)$, has no directed cycle, a self-loop counting
as a cycle. This is the state $x^*$ defined by recursion along that graph:
$x^*_i = \mathrm{in}_i(y)/\mathrm{out}_i(y)$, where $y_j = x^*_j$ for $j \in h(x_i)$ and
$y_j = 0$ for the other states $j$.

Source: introduced here, for the substitution along the graph in the proof of Proposition 2 of
[M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for parameter
estimation in non-linear ordinary differential equation models* (§2.2, proof of Proposition 2)
(not read; unverified)][rosenblatt2016customized], which is carried out there for tree-like
steady-state graphs by removing one state without heads at a time (§2.2, proof of
Proposition 2) (not read; unverified). -/
noncomputable def steadyState [Finite ι] (h : F.graph.IsAcyclic) : ι → ℝ :=
  F.steadyStateWith ∅ 0 (Digraph.isAcyclic_of_le (fun _ _ hji => hji.1) h)

/-- **The value of a state from the values of its heads.** Let $f$ be a vector field on
$\mathbb R^\iota$ with a steady-state form: real functions $\mathrm{in}_i$, $\mathrm{out}_i$ and
head sets $h(x_i) \subseteq \iota$ such that at every state $x$ with nonnegative coordinates
$f_i(x) = \mathrm{in}_i(x) - x_i\,\mathrm{out}_i(x)$, $\mathrm{in}_i(x) \ge 0$ and
$\mathrm{out}_i(x) > 0$, where $\mathrm{in}_i$ and $\mathrm{out}_i$ depend on such states only
through the coordinates in $h(x_i)$. Let $x \in \mathbb R^\iota$ have nonnegative coordinates, let
$i \in \iota$ and put $v = \mathrm{in}_i(x)/\mathrm{out}_i(x)$. Then $v \ge 0$; the quotient
$\mathrm{in}_i(y)/\mathrm{out}_i(y)$ equals $v$ at every state $y$ with nonnegative coordinates
that agrees with $x$ on $h(x_i)$, which, when $h(x_i)$ is empty, means every such state $y$; and
if $i \notin h(x_i)$, the state $x'$ obtained from $x$ by replacing its $i$-th coordinate with
$v$ has nonnegative coordinates and satisfies the $i$-th steady-state equation $f_i(x') = 0$.
Whether or not $i \in h(x_i)$, the $i$-th steady-state equation $f_i(x) = 0$ holds exactly when
$x_i = v$.

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.1,
Proposition 1) (not read; unverified)][rosenblatt2016customized], which is stated there for the
flux models of §2.1, Eqs. (3)–(6) (not read; unverified); the statement for a general vector field
is derived here. -/
theorem headValue_spec [DecidableEq ι] {x : ι → ℝ} (hx : 0 ≤ x) (i : ι) :
    0 ≤ F.inFlux i x / F.outRate i x ∧
    (∀ y : ι → ℝ, 0 ≤ y → (∀ j ∈ F.heads i, y j = x j) →
      F.inFlux i y / F.outRate i y = F.inFlux i x / F.outRate i x) ∧
    (i ∉ F.heads i →
      0 ≤ Function.update x i (F.inFlux i x / F.outRate i x) ∧
      f (Function.update x i (F.inFlux i x / F.outRate i x)) i = 0) ∧
    (x i = F.inFlux i x / F.outRate i x ↔ f x i = 0) := by
  have hpos := F.outRate_pos x hx i
  have hv : 0 ≤ F.inFlux i x / F.outRate i x := div_nonneg (F.inFlux_nonneg x hx i) hpos.le
  refine ⟨hv, fun y hy hyx => ?_, fun hi => ?_, ?_⟩
  rotate_right
  · rw [F.field_eq x hx i, sub_eq_zero, eq_div_iff hpos.ne', eq_comm]
  · rw [F.inFlux_congr i y x hy hx hyx, F.outRate_congr i y x hy hx hyx]
  · have hu : 0 ≤ Function.update x i (F.inFlux i x / F.outRate i x) := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hv
      · simpa [Function.update_of_ne hj] using hx j
    have hagree : ∀ j ∈ F.heads i, Function.update x i (F.inFlux i x / F.outRate i x) j = x j :=
      fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    refine ⟨hu, ?_⟩
    rw [F.field_eq _ hu i, F.inFlux_congr i _ x hu hx hagree, F.outRate_congr i _ x hu hx hagree,
      Function.update_self, div_mul_cancel₀ _ hpos.ne', sub_self]

theorem steadyStateWith_of_mem [Finite ι] {P : Set ι} (a : ι → ℝ)
    (h : (F.graphWithout P).IsAcyclic) {j : ι} (hj : j ∈ P) : F.steadyStateWith P a h j = a j := by
  rw [steadyStateWith, WellFounded.fix_eq]
  simp only [hj, ↓reduceDIte]

open Classical in
theorem steadyStateWith_eq_ite [Finite ι] (P : Set ι) (a : ι → ℝ)
    (h : (F.graphWithout P).IsAcyclic) (i : ι) :
    F.steadyStateWith P a h i = if i ∈ P then a i else
      F.inFlux i (fun j => if j ∈ F.heads i then F.steadyStateWith P a h j else 0) /
        F.outRate i (fun j => if j ∈ F.heads i then F.steadyStateWith P a h j else 0) := by
  have hfix : F.steadyStateWith P a h i = if hi : i ∈ P then a i else
      F.inFlux i (fun j => if hj : j ∈ F.heads i then
          (if hjP : j ∈ P then a j else F.steadyStateWith P a h j) else 0) /
        F.outRate i (fun j => if hj : j ∈ F.heads i then
          (if hjP : j ∈ P then a j else F.steadyStateWith P a h j) else 0) :=
    WellFounded.fix_eq _ _ i
  have key : ∀ j, (if hj : j ∈ F.heads i then
      (if hjP : j ∈ P then a j else F.steadyStateWith P a h j) else 0) =
      (if j ∈ F.heads i then F.steadyStateWith P a h j else 0) := by
    intro j
    by_cases hj : j ∈ F.heads i
    · by_cases hjP : j ∈ P
      · simp only [hj, hjP, ↓reduceDIte, ↓reduceIte, F.steadyStateWith_of_mem a h hjP]
      · simp only [hj, hjP, ↓reduceDIte, ↓reduceIte]
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
  rw [hfix]
  by_cases hi : i ∈ P
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
  · simp only [hi, ↓reduceDIte, ↓reduceIte, key]

theorem steadyStateWith_nonneg [Finite ι] {P : Set ι} {a : ι → ℝ} (ha : ∀ j ∈ P, 0 ≤ a j)
    (h : (F.graphWithout P).IsAcyclic) : 0 ≤ F.steadyStateWith P a h := by
  classical
  intro i
  induction i using (Digraph.isAcyclic_iff_wellFounded.mp h).induction with
  | _ i ih =>
    rw [Pi.zero_apply, steadyStateWith_eq_ite]
    by_cases hi : i ∈ P
    · simp only [hi, ↓reduceIte]
      exact ha i hi
    · simp only [hi, ↓reduceIte]
      have hy : 0 ≤ fun j => if j ∈ F.heads i then F.steadyStateWith P a h j else 0 := by
        intro j
        by_cases hj : j ∈ F.heads i
        · by_cases hjP : j ∈ P
          · simpa [hj, F.steadyStateWith_of_mem a h hjP] using ha j hjP
          · simpa [hj] using ih j ⟨hj, hi, hjP⟩
        · simp [hj]
      exact div_nonneg (F.inFlux_nonneg _ hy i) (F.outRate_pos _ hy i).le

/-- **Back-substitution with free parameters.** Let $\iota$ be a finite set of states and $f$ a
vector field on $\mathbb R^\iota$ with a steady-state form: real functions $\mathrm{in}_i$,
$\mathrm{out}_i$ and head sets $h(x_i) \subseteq \iota$ such that at every state $x$ with
nonnegative coordinates $f_i(x) = \mathrm{in}_i(x) - x_i\,\mathrm{out}_i(x)$,
$\mathrm{in}_i(x) \ge 0$ and $\mathrm{out}_i(x) > 0$, where $\mathrm{in}_i$ and $\mathrm{out}_i$
depend on such states only through the coordinates in $h(x_i)$. Let $P \subseteq \iota$ be a set
of states taken as free parameters, with values $a_j \ge 0$ ($j \in P$): their steady-state
equations are dropped and their edges removed. Suppose the steady-state graph without the edges
of the states of $P$ (an edge $x_j \to x_i$ whenever $j \in h(x_i)$, $i \notin P$ and
$j \notin P$) has no directed cycle, a self-loop counting as a cycle. Let $x^*$ be the state
defined by recursion along that graph by $x^*_j = a_j$ for $j \in P$ and
$x^*_i = \mathrm{in}_i(y)/\mathrm{out}_i(y)$ for $i \notin P$, where $y$ agrees with $x^*$ on
$h(x_i)$ and vanishes elsewhere. Then every coordinate of $x^*$ is nonnegative, $x^*_j = a_j$ for
every $j \in P$, and for every state $i \notin P$,
$x^*_i = \mathrm{in}_i(x^*)/\mathrm{out}_i(x^*)$ and $f_i(x^*) = 0$.

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2, Proposition 2
and its proof, and the paragraphs after Definition 5)
(not read; unverified)][rosenblatt2016customized], which describes there states taken as free
parameters, with their equations dropped and their edges removed, before back-substitution (§2.2,
after Definition 5) (not read; unverified); the statement for a general vector field and any set
$P$ is derived here. -/
theorem steadyStateWith_spec [Finite ι] {P : Set ι} {a : ι → ℝ} (ha : ∀ j ∈ P, 0 ≤ a j)
    (h : (F.graphWithout P).IsAcyclic) :
    0 ≤ F.steadyStateWith P a h ∧ (∀ j ∈ P, F.steadyStateWith P a h j = a j) ∧
    (∀ i, i ∉ P → F.steadyStateWith P a h i =
      F.inFlux i (F.steadyStateWith P a h) / F.outRate i (F.steadyStateWith P a h)) ∧
    ∀ i, i ∉ P → f (F.steadyStateWith P a h) i = 0 := by
  classical
  have hnn := F.steadyStateWith_nonneg ha h
  have heq : ∀ i, i ∉ P → F.steadyStateWith P a h i =
      F.inFlux i (F.steadyStateWith P a h) / F.outRate i (F.steadyStateWith P a h) := by
    intro i hi
    have hy : 0 ≤ fun j => if j ∈ F.heads i then F.steadyStateWith P a h j else 0 := by
      intro j
      by_cases hj : j ∈ F.heads i
      · simpa [hj] using hnn j
      · simp [hj]
    have hagree : ∀ j ∈ F.heads i,
        (fun j => if j ∈ F.heads i then F.steadyStateWith P a h j else 0) j =
          F.steadyStateWith P a h j :=
      fun j hj => by simp [hj]
    rw [steadyStateWith_eq_ite]
    simp only [hi, ↓reduceIte]
    rw [F.inFlux_congr i _ _ hy hnn hagree, F.outRate_congr i _ _ hy hnn hagree]
  refine ⟨hnn, fun j hj => F.steadyStateWith_of_mem a h hj, heq, fun i hi => ?_⟩
  rw [F.field_eq _ hnn i, heq i hi, div_mul_cancel₀ _ (F.outRate_pos _ hnn i).ne', sub_self]

/-- **A state of a conserved quantity taken as a free parameter.** Let $\iota$ be a finite set of
states and $f$ a vector field on $\mathbb R^\iota$ with a steady-state form: real functions
$\mathrm{in}_i$, $\mathrm{out}_i$ and head sets $h(x_i) \subseteq \iota$ such that at every state
$x$ with nonnegative coordinates $f_i(x) = \mathrm{in}_i(x) - x_i\,\mathrm{out}_i(x)$,
$\mathrm{in}_i(x) \ge 0$ and $\mathrm{out}_i(x) > 0$, where $\mathrm{in}_i$ and $\mathrm{out}_i$
depend on such states only through the coordinates in $h(x_i)$. Let $c \in \iota$ and $a \ge 0$,
and suppose the steady-state graph without the edges of $x_c$ (an edge $x_j \to x_i$ whenever
$j \in h(x_i)$ and $i, j \ne c$) has no directed cycle, a self-loop counting as a cycle. Let $x^*$
be the state defined by recursion along that graph by $x^*_c = a$ and
$x^*_i = \mathrm{in}_i(y)/\mathrm{out}_i(y)$ for $i \ne c$, where $y$ agrees with $x^*$ on
$h(x_i)$ and vanishes elsewhere. Let $\Phi \colon \mathbb R^\iota \to \mathbb R$ be a conserved
quantity of $\dot x = f(x)$ in the infinitesimal sense (at every point $y$ where $\Phi$ is
differentiable, its derivative in the direction $f(y)$ vanishes) that is differentiable at $x^*$
with a nonzero partial derivative $\partial \Phi / \partial x_c$ at $x^*$. Then every coordinate
of $x^*$ is nonnegative, $x^*_c = a$, and $x^*$ is a steady state: $f(x^*) = 0$. The nonzero
partial derivative is the precise form, at the point $x^*$, of $\Phi$ involving $x_c$; for a
linear conserved quantity $w \cdot x$ it reads $w_c \ne 0$.

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2, Definition 5 and
the paragraph after it) (not read; unverified)][rosenblatt2016customized], which describes there
the splitting of a cycle by a conserved quantity: a state of the cycle occurring in it becomes a
free parameter, with its equation dropped and its edges removed (§2.2, after Definition 5)
(not read; unverified); the statement for a general vector field and a differentiable conserved
quantity is derived here. -/
theorem steadyStateWith_conserved [Finite ι] [DecidableEq ι] {c : ι} {a : ℝ} (ha : 0 ≤ a)
    (h : (F.graphWithout {c}).IsAcyclic) {Φ : (ι → ℝ) → ℝ}
    (hΦ : ∀ y, fderiv ℝ Φ y (f y) = 0)
    (hc : fderiv ℝ Φ (F.steadyStateWith {c} (fun _ => a) h) (Pi.single c 1) ≠ 0) :
    0 ≤ F.steadyStateWith {c} (fun _ => a) h ∧ F.steadyStateWith {c} (fun _ => a) h c = a ∧
      f (F.steadyStateWith {c} (fun _ => a) h) = 0 := by
  obtain ⟨hnn, hval, -, hf⟩ := F.steadyStateWith_spec (P := {c}) (fun _ _ => ha) h
  exact ⟨hnn, hval c (Set.mem_singleton c),
    eq_zero_of_fderiv_apply_eq_zero hΦ hc fun i hi => hf i (by simpa using hi)⟩

/-- **Back-substitution on a tree-like steady-state graph.** Let $\iota$ be a finite set of states
and $f$ a vector field on $\mathbb R^\iota$ with a steady-state form: real functions
$\mathrm{in}_i$, $\mathrm{out}_i$ and head sets $h(x_i) \subseteq \iota$ such that at every state
$x$ with nonnegative coordinates $f_i(x) = \mathrm{in}_i(x) - x_i\,\mathrm{out}_i(x)$,
$\mathrm{in}_i(x) \ge 0$ and $\mathrm{out}_i(x) > 0$, where $\mathrm{in}_i$ and $\mathrm{out}_i$
depend on such states only through the coordinates in $h(x_i)$. Suppose the steady-state graph,
with an edge $x_j \to x_i$ whenever $j \in h(x_i)$, has no directed cycle, a self-loop counting
as a cycle. Let $x^*$ be the state defined by recursion along the graph by
$x^*_i = \mathrm{in}_i(y)/\mathrm{out}_i(y)$, where $y$ agrees with $x^*$ on $h(x_i)$ and
vanishes elsewhere. Then every coordinate of $x^*$ is nonnegative,
$x^*_i = \mathrm{in}_i(x^*)/\mathrm{out}_i(x^*)$ for every state $i$, and $x^*$ is a steady
state: $f(x^*) = 0$.

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2, Definitions 3
and 4, Proposition 2 and its proof) (not read; unverified)][rosenblatt2016customized], which is
stated there for the flux models of §2.1, Eqs. (3)–(6) (not read; unverified); the statement for
a general vector field is derived here. -/
theorem steadyState_spec [Finite ι] (h : F.graph.IsAcyclic) :
    0 ≤ F.steadyState h ∧
    (∀ i, F.steadyState h i =
      F.inFlux i (F.steadyState h) / F.outRate i (F.steadyState h)) ∧
    f (F.steadyState h) = 0 := by
  obtain ⟨hnn, -, heq, hf⟩ :=
    F.steadyStateWith_spec (P := ∅) (a := 0) (fun j hj => absurd hj (Set.notMem_empty j))
      (Digraph.isAcyclic_of_le (fun _ _ hji => hji.1) h)
  exact ⟨hnn, fun i => heq i (Set.notMem_empty i), funext fun i => hf i (Set.notMem_empty i)⟩

end SteadyStateForm

/-- **Written terms of the steady-state equations.** Let $\iota$ index finitely many states and
$\rho$ finitely many fluxes, and let $S \in \mathbb R^{\iota \times \rho}$ be a real matrix, the
stoichiometry matrix of the model $\dot x = S\,F(x, p)$ with fluxes $F_l = k_l\,G_l(x, q)$, flux
parameters $k \in \mathbb R^\rho$, additional parameters $q$ and $p = (k, q)$. The written terms
are the pairs $(i, l)$ of a state $i$ and a flux $l$ with $S_{il} \ne 0$. The term of $(i, l)$ is
$S_{il}\,k_l\,G_l(x, q)$: it belongs to the $i$-th steady-state equation
$0 = \sum_l S_{il}\,k_l\,G_l(x, q)$ written out term by term, with the terms of a zero
coefficient $S_{il}$ left out, and the flux parameter $k_l$ is written in it.

Source: introduced here, for the appearances of the flux parameters in the steady-state equations
counted in [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2, Proposition 3;
§2.1, Eqs. (3)–(4)) (not read; unverified)][rosenblatt2016customized]. -/
noncomputable def writtenTerms [Fintype ι] [Fintype ρ] (S : Matrix ι ρ ℝ) : Finset (ι × ρ) :=
  {p | S p.1 p.2 ≠ 0}

/-- **The written terms make up the steady-state equations.** Let $\iota$ index finitely many
states and $\rho$ finitely many fluxes, let $S \in \mathbb R^{\iota \times \rho}$ be a real matrix,
$k \in \mathbb R^\rho$ a vector of flux parameters and, for each flux $l$, $G_l(x, q)$ a real
number depending on the state $x \in \mathbb R^\iota$ and on a fixed value $q$ of the additional
parameters, and write $f_i(x) = \sum_{l \in \rho} S_{il}\,k_l\,G_l(x, q)$ for the vector field of
$\dot x = S\,F(x, p)$ with fluxes $F_l = k_l\,G_l(x, q)$ and $p = (k, q)$. The written terms are the
pairs $(i, l)$ with $S_{il} \ne 0$. For every $x \in \mathbb R^\iota$ and every state $i$,
$f_i(x)$ is the sum of $S_{il}\,k_l\,G_l(x, q)$ over the written terms $(i, l)$ whose state is $i$.

Source: derived here, for the flux models of [M. Rosenblatt, J. Timmer and D. Kaschek,
*Customized steady-state constraints for parameter estimation in non-linear ordinary differential
equation models* (§2.1, Eqs. (3)–(4)) (not read; unverified)][rosenblatt2016customized]. -/
theorem fluxField_apply_eq_sum_writtenTerms [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (S : Matrix ι ρ ℝ) (k : ρ → ℝ) (G : ρ → (ι → ℝ) → Q → ℝ) (q : Q) (x : ι → ℝ) (i : ι) :
    fluxField S k G q x i =
      ∑ p ∈ writtenTerms S with p.1 = i, S p.1 p.2 * (k p.2 * G p.2 x q) := by
  have hne : ∑ l, S i l * (k l * G l x q) =
      ∑ l ∈ univ with S i l ≠ 0, S i l * (k l * G l x q) :=
    (Finset.sum_filter_of_ne fun l _ hl => left_ne_zero_of_mul hl).symm
  rw [fluxField_apply, hne]
  refine Finset.sum_nbij' (fun l => (i, l)) (fun p => p.2) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simpa [writtenTerms] using hl
  · rintro ⟨a, b⟩ hp
    simp only [writtenTerms, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hab, rfl⟩ := hp
    simpa using hab
  · intro l _
    rfl
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter] at hp
    simp [hp.2]
  · intro l _
    rfl

/-- **Counting the written appearances of a flux parameter.** Let $\iota$ index finitely many
states and $\rho$ finitely many fluxes, and let $S \in \mathbb R^{\iota \times \rho}$ be a real
matrix, the stoichiometry matrix of the model $\dot x = S\,F(x, p)$ with fluxes
$F_j = k_j\,G_j(x, q)$, flux parameters $k \in \mathbb R^\rho$ and $p = (k, q)$. Write the $i$-th
steady-state equation out term by term as $0 = \sum_j S_{ij}\,k_j\,G_j(x, q)$, with the terms of
a zero coefficient $S_{ij}$ left out; its written terms are the pairs $(i, j)$ with
$S_{ij} \ne 0$ and the flux parameter $k_j$ is written in the term of $(i, j)$. For every flux
$l$: $k_l$ is written in the $i$-th steady-state equation exactly when $S_{il} \ne 0$, and the
number of written terms in which $k_l$ is written equals the number of nonzero entries of the
column $l$ of $S$.

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2,
Proposition 3) (not read; unverified)][rosenblatt2016customized], which counts there the
appearances of $k_l$ in the steady-state equations of the flux models of Eqs. (2)–(4) (§1 and
§2.1) (not read; unverified). -/
theorem mem_writtenTerms_iff_and_card [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (S : Matrix ι ρ ℝ) (l : ρ) :
    (∀ i, (i, l) ∈ writtenTerms S ↔ S i l ≠ 0) ∧
    #{p ∈ writtenTerms S | p.2 = l} = #{i | S i l ≠ 0} := by
  refine ⟨fun i => by simp [writtenTerms], ?_⟩
  refine Finset.card_nbij' (fun p => p.1) (fun i => (i, l)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [writtenTerms, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hab, rfl⟩ := hp
    simpa using hab
  · intro i hi
    simpa [writtenTerms] using hi
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    simp [hp.2]
  · intro i _
    rfl

/-- **Dependence of a steady-state equation on a flux parameter.** Let $\iota$ index the states
and $\rho$ finitely many fluxes, let $S \in \mathbb R^{\iota \times \rho}$ be a real matrix and,
for each flux $l$, $G_l(x, q)$ a real number depending on the state $x \in \mathbb R^\iota$ and on
a fixed value $q$ of the additional parameters, and write
$f_i(x; k) = \sum_{l \in \rho} S_{il}\,k_l\,G_l(x, q)$ for the $i$-th component of the vector
field of $\dot x = S\,F(x, p)$ with fluxes $F_l = k_l\,G_l(x, q)$, flux parameters
$k \in \mathbb R^\rho$ and $p = (k, q)$. The $i$-th steady-state equation $f_i = 0$ changes with
the flux parameter $k_l$ when there are a state $x$ with nonnegative coordinates and two parameter
vectors $k, k' \in \mathbb R^\rho$ that differ at most in the coordinate $l$ such that
$f_i(x; k') \ne f_i(x; k)$.

Source: introduced here, for the flux models of [M. Rosenblatt, J. Timmer and D. Kaschek,
*Customized steady-state constraints for parameter estimation in non-linear ordinary differential
equation models* (§2.1, Eqs. (3)–(4)) (not read; unverified)][rosenblatt2016customized]. -/
def FluxParamOccurs [Fintype ρ] (S : Matrix ι ρ ℝ) (G : ρ → (ι → ℝ) → Q → ℝ) (q : Q) (i : ι)
    (l : ρ) : Prop :=
  ∃ x : ι → ℝ, 0 ≤ x ∧ ∃ k k' : ρ → ℝ, (∀ j, j ≠ l → k' j = k j) ∧
    fluxField S k' G q x i ≠ fluxField S k G q x i

-- Unfolding lemma for importers: `FluxParamOccurs` in terms of the vector field.
theorem fluxParamOccurs_iff [Fintype ρ] {S : Matrix ι ρ ℝ} {G : ρ → (ι → ℝ) → Q → ℝ} {q : Q}
    {i : ι} {l : ρ} :
    FluxParamOccurs S G q i l ↔ ∃ x : ι → ℝ, 0 ≤ x ∧ ∃ k k' : ρ → ℝ,
      (∀ j, j ≠ l → k' j = k j) ∧ fluxField S k' G q x i ≠ fluxField S k G q x i :=
  Iff.rfl

-- Changing only the flux parameter `k l` changes the `i`-th component by
-- `S i l * (k' l - k l) * G l x q`.
private theorem fluxField_sub_of_eq_off [Fintype ρ] (S : Matrix ι ρ ℝ) (G : ρ → (ι → ℝ) → Q → ℝ)
    (q : Q) (x : ι → ℝ) (i : ι) (l : ρ) {k k' : ρ → ℝ} (hk : ∀ j, j ≠ l → k' j = k j) :
    fluxField S k' G q x i - fluxField S k G q x i = S i l * (k' l - k l) * G l x q := by
  rw [fluxField_apply, fluxField_apply, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single l (fun j _ hj => by rw [hk j hj, sub_self]) (by simp)]
  ring

open Classical in
/-- **The steady-state equations that change with a flux parameter.** Let $\iota$ index finitely
many states and $\rho$ finitely many fluxes, let $S \in \mathbb R^{\iota \times \rho}$ be a real
matrix and, for each flux $j$, $G_j(x, q)$ a real number depending on the state
$x \in \mathbb R^\iota$ and on a fixed value $q$ of the additional parameters, and write
$f_i(x; k) = \sum_{j \in \rho} S_{ij}\,k_j\,G_j(x, q)$ for the vector field of
$\dot x = S\,F(x, p)$ with fluxes $F_j = k_j\,G_j(x, q)$, flux parameters $k \in \mathbb R^\rho$
and $p = (k, q)$. Say that the $i$-th steady-state equation changes with $k_l$ when some state $x$
with nonnegative coordinates and some $k, k' \in \mathbb R^\rho$ that differ at most in the
coordinate $l$ give $f_i(x; k') \ne f_i(x; k)$. Let $l$ be a flux with $G_l(x, q) \ne 0$ for some
state $x$ with nonnegative coordinates. Then the $i$-th steady-state equation changes with $k_l$
exactly when $S_{il} \ne 0$, and the number of states $i$ whose steady-state equation changes
with $k_l$ equals the number of nonzero entries of the column $l$ of $S$.

Source: derived here, for the flux models of [M. Rosenblatt, J. Timmer and D. Kaschek,
*Customized steady-state constraints for parameter estimation in non-linear ordinary differential
equation models* (§2.1, Eqs. (3)–(4)) (not read; unverified)][rosenblatt2016customized], whose
Proposition 3 counts the written appearances of $k_l$ rather than this dependence (§2.2)
(not read; unverified). -/
theorem fluxParamOccurs_iff_and_card [Fintype ι] [Fintype ρ] (S : Matrix ι ρ ℝ)
    (G : ρ → (ι → ℝ) → Q → ℝ) (q : Q) (l : ρ) (hG : ∃ x : ι → ℝ, 0 ≤ x ∧ G l x q ≠ 0) :
    (∀ i, FluxParamOccurs S G q i l ↔ S i l ≠ 0) ∧
    #{i | FluxParamOccurs S G q i l} = #{i | S i l ≠ 0} := by
  have hiff : ∀ i, FluxParamOccurs S G q i l ↔ S i l ≠ 0 := by
    intro i
    constructor
    · rintro ⟨x, -, k, k', hk, hne⟩ hS
      apply hne
      rw [← sub_eq_zero, fluxField_sub_of_eq_off S G q x i l hk, hS, zero_mul, zero_mul]
    · intro hS
      obtain ⟨x, hx, hGx⟩ := hG
      refine ⟨x, hx, 0, Function.update 0 l 1, fun j hj => Function.update_of_ne hj _ _, ?_⟩
      intro heq
      have hsub := fluxField_sub_of_eq_off S G q x i l
        (k := 0) (k' := Function.update 0 l 1) (fun j hj => Function.update_of_ne hj _ _)
      rw [heq, sub_self, Function.update_self, Pi.zero_apply, sub_zero, mul_one] at hsub
      exact mul_ne_zero hS hGx hsub.symm
  refine ⟨hiff, ?_⟩
  congr 1
  ext i
  simp [hiff i]

/-- **A flux parameter written in one steady-state equation only.** Let $\iota$ index finitely
many states and $\rho$ finitely many fluxes, let $S \in \mathbb R^{\iota \times \rho}$ be a real
matrix and, for each flux $m$, $G_m(x, q)$ a real number depending on the state
$x \in \mathbb R^\iota$ and on a fixed value $q$ of the additional parameters, and write
$f_j(x; k) = \sum_{m \in \rho} S_{jm}\,k_m\,G_m(x, q)$ for the vector field of
$\dot x = S\,F(x, p)$ with fluxes $F_m = k_m\,G_m(x, q)$, flux parameters $k \in \mathbb R^\rho$
and $p = (k, q)$. Let $i \in \iota$ and $l \in \rho$ with $S_{jl} = 0$ for every $j \ne i$. Then for
every state $j \ne i$: $k_l$ is not written in the $j$-th steady-state equation (the pair $(j, l)$
is not a written term, a pair with $S_{jl} \ne 0$); the $j$-th steady-state equation does not
change with $k_l$ (no state $x$ with nonnegative coordinates and no $k, k'$ that differ at most in
the coordinate $l$ give $f_j(x; k') \ne f_j(x; k)$); and for every $k \in \mathbb R^\rho$, every
function $E \colon \mathbb R^\iota \to \mathbb R$ and every $x \in \mathbb R^\iota$,
$f_j(x; k') = f_j(x; k)$, where $k'$ is $k$ with $k_l$ replaced by $E(x)$.

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2, Proposition 3
and the paragraph after it) (not read; unverified)][rosenblatt2016customized], which states
there that a flux parameter appearing in one steady-state equation only splits a cycle and leaves
the rest of the steady-state graph unchanged (§2.2, after Proposition 3)
(not read; unverified); the form for any real matrix $S$ and any real functions $G_m$ is derived
here. -/
theorem fluxField_update_apply_eq_of_single_entry [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (S : Matrix ι ρ ℝ) (G : ρ → (ι → ℝ) → Q → ℝ) (q : Q) {i : ι} {l : ρ}
    (hcol : ∀ j, j ≠ i → S j l = 0) (j : ι) (hj : j ≠ i) :
    (j, l) ∉ writtenTerms S ∧ ¬ FluxParamOccurs S G q j l ∧
      ∀ (k : ρ → ℝ) (E : (ι → ℝ) → ℝ) (x : ι → ℝ),
        fluxField S (Function.update k l (E x)) G q x j = fluxField S k G q x j := by
  refine ⟨by simp [writtenTerms, hcol j hj], ?_, fun k E x => ?_⟩
  · rintro ⟨x, -, k, k', hk, hne⟩
    apply hne
    rw [← sub_eq_zero, fluxField_sub_of_eq_off S G q x j l hk, hcol j hj, zero_mul, zero_mul]
  · rw [← sub_eq_zero, fluxField_sub_of_eq_off S G q x j l (k := k)
      (k' := Function.update k l (E x)) (fun m hm => Function.update_of_ne hm _ _), hcol j hj,
      zero_mul, zero_mul]

/-- **Solving a steady-state equation for a flux parameter.** Let $\iota$ index the states and
$\rho$ finitely many fluxes, let $S \in \mathbb R^{\iota \times \rho}$ be a real matrix,
$k \in \mathbb R^\rho$ a vector of flux parameters and, for each flux $j$, $G_j(x, q)$ a real
number depending on the state $x \in \mathbb R^\iota$ and on a fixed value $q$ of the additional
parameters, and write $f_i(x) = \sum_{j \in \rho} S_{ij}\,k_j\,G_j(x, q)$ for the vector field of
$\dot x = S\,F(x, p)$ with fluxes $F_j = k_j\,G_j(x, q)$ and $p = (k, q)$. Let
$x \in \mathbb R^\iota$, $i \in \iota$ and $l \in \rho$ with $S_{il}\,G_l(x, q) \ne 0$. Then the
$i$-th steady-state equation $f_i(x) = 0$ holds exactly when

$$k_l = -\frac{1}{S_{il}\,G_l(x, q)} \sum_{j \ne l} S_{ij}\,k_j\,G_j(x, q).$$

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2,
Eq. (7)) (not read; unverified)][rosenblatt2016customized], which gives there this value of $k_l$,
obtained by solving the $i$-th steady-state equation for a state $x_i$ on a cycle (§2.2, before
Eq. (7)) (not read; unverified); the equivalence, under the condition $S_{il}\,G_l(x, q) \ne 0$,
is derived here. -/
theorem fluxField_apply_eq_zero_iff [Fintype ρ] [DecidableEq ρ] {S : Matrix ι ρ ℝ}
    {k : ρ → ℝ} {G : ρ → (ι → ℝ) → Q → ℝ} {q : Q} {x : ι → ℝ} {i : ι} {l : ρ}
    (h : S i l * G l x q ≠ 0) :
    fluxField S k G q x i = 0 ↔
      k l = -(1 / (S i l * G l x q)) * ∑ j ∈ univ.erase l, S i j * k j * G j x q := by
  have hsum : fluxField S k G q x i =
      S i l * G l x q * k l + ∑ j ∈ univ.erase l, S i j * k j * G j x q := by
    rw [fluxField_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [hsum]
  constructor
  · intro h0
    have h1 : S i l * G l x q * k l = -∑ j ∈ univ.erase l, S i j * k j * G j x q := by linarith
    calc k l = 1 / (S i l * G l x q) * (S i l * G l x q * k l) := by
          rw [← mul_assoc, one_div_mul_cancel h, one_mul]
      _ = -(1 / (S i l * G l x q)) * ∑ j ∈ univ.erase l, S i j * k j * G j x q := by
          rw [h1, mul_neg, neg_mul]
  · intro hk
    rw [hk, ← mul_assoc, mul_neg, mul_one_div_cancel h, neg_one_mul, neg_add_cancel]

/-- **Splitting a cycle by solving for a flux parameter written once.** Let $\iota$ index
finitely many states and $\rho$ finitely many fluxes, let $S \in \mathbb R^{\iota \times \rho}$ be
a real matrix, $k \in \mathbb R^\rho$ a vector of flux parameters and, for each flux $m$,
$G_m(x, q)$ a real number depending on the state $x \in \mathbb R^\iota$ and on a fixed value $q$
of the additional parameters, and let $f(x) = S\,F(x, p)$, with
$f_j(x) = \sum_{m \in \rho} S_{jm}\,k_m\,G_m(x, q)$, be the vector field of
$\dot x = S\,F(x, p)$ with fluxes $F_m = k_m\,G_m(x, q)$ and $p = (k, q)$. Let $f$ have a
steady-state form: real functions $\mathrm{in}_j$, $\mathrm{out}_j$ and head sets $h(x_j)$ such
that at every state $x$ with nonnegative coordinates
$f_j(x) = \mathrm{in}_j(x) - x_j\,\mathrm{out}_j(x)$, $\mathrm{in}_j(x) \ge 0$ and
$\mathrm{out}_j(x) > 0$, where $\mathrm{in}_j$ and $\mathrm{out}_j$ depend on such states only
through the coordinates in $h(x_j)$. Let $i \in \iota$ and $l \in \rho$ with $S_{jl} = 0$ for every
$j \ne i$, and let $a \ge 0$. Suppose the steady-state graph without the edges of $x_i$ (an edge
$x_j \to x_m$ whenever $j \in h(x_m)$ and $j, m \ne i$) has no directed cycle, a self-loop counting
as a cycle, and let $x^*$ be the state defined by recursion along that graph by $x^*_i = a$ and
$x^*_m = \mathrm{in}_m(y)/\mathrm{out}_m(y)$ for $m \ne i$, where $y$ agrees with $x^*$ on
$h(x_m)$ and vanishes elsewhere. If $S_{il}\,G_l(x^*, q) \ne 0$, then every coordinate of $x^*$ is
nonnegative, $x^*_i = a$, and $x^*$ is a steady state of the model whose flux parameters are those
of $k$ with $k_l$ replaced by

$$-\frac{1}{S_{il}\,G_l(x^*, q)} \sum_{m \ne l} S_{im}\,k_m\,G_m(x^*, q).$$

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2, Eq. (7),
Proposition 3 and the paragraph after it) (not read; unverified)][rosenblatt2016customized],
which describes there the splitting of a cycle by solving, for a flux parameter, the steady-state
equation of one of its states (§2.2, before Eq. (7)) (not read; unverified); the statement for
any real matrix $S$, any real functions $G_m$ and a general steady-state form is derived here. -/
theorem fluxField_update_steadyStateWith_eq_zero [Finite ι] [Fintype ρ] [DecidableEq ρ]
    {S : Matrix ι ρ ℝ} {k : ρ → ℝ} {G : ρ → (ι → ℝ) → Q → ℝ} {q : Q}
    (F : SteadyStateForm (fluxField S k G q)) {i : ι} {l : ρ} (hcol : ∀ j, j ≠ i → S j l = 0)
    {a : ℝ} (ha : 0 ≤ a) (h : (F.graphWithout {i}).IsAcyclic)
    (hne : S i l * G l (F.steadyStateWith {i} (fun _ => a) h) q ≠ 0) :
    0 ≤ F.steadyStateWith {i} (fun _ => a) h ∧ F.steadyStateWith {i} (fun _ => a) h i = a ∧
      fluxField S (Function.update k l
        (-(1 / (S i l * G l (F.steadyStateWith {i} (fun _ => a) h) q)) *
          ∑ m ∈ univ.erase l, S i m * k m * G m (F.steadyStateWith {i} (fun _ => a) h) q)) G q
        (F.steadyStateWith {i} (fun _ => a) h) = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨hnn, hval, -, hf⟩ := F.steadyStateWith_spec (P := {i}) (fun _ _ => ha) h
  refine ⟨hnn, hval i (Set.mem_singleton i), funext fun j => ?_⟩
  set x := F.steadyStateWith {i} (fun _ => a) h
  by_cases hj : j = i
  · rw [hj, Pi.zero_apply, fluxField_apply_eq_zero_iff hne, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  · rw [Pi.zero_apply, (fluxField_update_apply_eq_of_single_entry S G q hcol j hj).2.2 k
      (fun _ => _) x]
    exact hf j (by simpa using hj)

/-- **The flux-parameter expression is nonnegative in dimension one.** Let $\iota$ index the
states and $\rho$ finitely many fluxes, let $S \in \mathbb R^{\iota \times \rho}$ be a real matrix,
$k \in \mathbb R^\rho$ a vector of flux parameters and, for each flux $j$, $G_j(x, q)$ a real
number depending on the state $x \in \mathbb R^\iota$ and on a fixed value $q$ of the additional
parameters, for the model $\dot x = S\,F(x, p)$ with fluxes $F_j = k_j\,G_j(x, q)$ and
$p = (k, q)$. Suppose $k_j \ge 0$ for every flux $j$, let $x \in \mathbb R^\iota$ satisfy
$G_j(x, q) \ge 0$ for every flux $j$, and let $i \in \iota$. Let $\mu_i$ be the number of fluxes
$j$ with $S_{ij} > 0$ (the in-fluxes of $x_i$) and $\nu_i$ the number with $S_{ij} < 0$ (its
out-fluxes). If $\min(\mu_i, \nu_i) = 1$, then some flux $l$ is the only in-flux of $x_i$
($S_{il} > 0$ and $\mu_i = 1$) or its only out-flux ($S_{il} < 0$ and $\nu_i = 1$). For every
flux $l$ that is the only in-flux or the only out-flux of $x_i$,

$$-\frac{1}{S_{il}\,G_l(x, q)} \sum_{j \ne l} S_{ij}\,k_j\,G_j(x, q) \ge 0,$$

with $1/0$ read as $0$.

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.3, Definition 6
and the sentence after it) (not read; unverified)][rosenblatt2016customized], which is stated
there for the flux models of §2.1 with nonnegative parameters (§1, after Eq. (1))
(not read; unverified); the sign computation for a real matrix $S$ is derived here. -/
theorem exists_onlySign_and_split_nonneg [Fintype ρ] [DecidableEq ρ] {S : Matrix ι ρ ℝ}
    {k : ρ → ℝ} {G : ρ → (ι → ℝ) → Q → ℝ} {q : Q} {x : ι → ℝ} {i : ι}
    (hk : ∀ j, 0 ≤ k j) (hG : ∀ j, 0 ≤ G j x q) :
    (min #{j | 0 < S i j} #{j | S i j < 0} = 1 →
      ∃ l, (0 < S i l ∧ #{j | 0 < S i j} = 1) ∨ (S i l < 0 ∧ #{j | S i j < 0} = 1)) ∧
    ∀ l, (0 < S i l ∧ #{j | 0 < S i j} = 1) ∨ (S i l < 0 ∧ #{j | S i j < 0} = 1) →
      0 ≤ -(1 / (S i l * G l x q)) * ∑ j ∈ univ.erase l, S i j * k j * G j x q := by
  refine ⟨fun hmin => ?_, fun l hl => ?_⟩
  · rcases min_choice #{j | 0 < S i j} #{j | S i j < 0} with h | h <;> rw [h] at hmin
    · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hmin
      have hmem : l ∈ ({j | 0 < S i j} : Finset ρ) := hl ▸ Finset.mem_singleton_self l
      exact ⟨l, Or.inl ⟨(Finset.mem_filter.mp hmem).2, by rw [hl, Finset.card_singleton]⟩⟩
    · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hmin
      have hmem : l ∈ ({j | S i j < 0} : Finset ρ) := hl ▸ Finset.mem_singleton_self l
      exact ⟨l, Or.inr ⟨(Finset.mem_filter.mp hmem).2, by rw [hl, Finset.card_singleton]⟩⟩
  · rcases hl with ⟨hpos, hcard⟩ | ⟨hneg, hcard⟩
    · -- every other entry of row `i` is nonpositive
      have hother : ∀ j, j ≠ l → S i j ≤ 0 := by
        intro j hj
        by_contra hgt
        have hgt : 0 < S i j := lt_of_not_ge hgt
        have hsub : ({j, l} : Finset ρ) ⊆ ({j | 0 < S i j} : Finset ρ) := by
          intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hm
          · simpa using hgt
          · rw [Finset.mem_singleton.mp hm]; simpa using hpos
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hj, hcard] at this
        omega
      have hsum : ∑ j ∈ univ.erase l, S i j * k j * G j x q ≤ 0 :=
        Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (hother j (Finset.ne_of_mem_erase hj)) (hk j)) (hG j)
      have hcoef : -(1 / (S i l * G l x q)) ≤ 0 :=
        neg_nonpos.mpr (one_div_nonneg.mpr (mul_nonneg hpos.le (hG l)))
      exact mul_nonneg_of_nonpos_of_nonpos hcoef hsum
    · -- every other entry of row `i` is nonnegative
      have hother : ∀ j, j ≠ l → 0 ≤ S i j := by
        intro j hj
        by_contra hlt
        have hlt : S i j < 0 := lt_of_not_ge hlt
        have hsub : ({j, l} : Finset ρ) ⊆ ({j | S i j < 0} : Finset ρ) := by
          intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hm
          · simpa using hlt
          · rw [Finset.mem_singleton.mp hm]; simpa using hneg
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hj, hcard] at this
        omega
      have hsum : 0 ≤ ∑ j ∈ univ.erase l, S i j * k j * G j x q :=
        Finset.sum_nonneg fun j hj =>
          mul_nonneg (mul_nonneg (hother j (Finset.ne_of_mem_erase hj)) (hk j)) (hG j)
      have hcoef : 0 ≤ -(1 / (S i l * G l x q)) :=
        neg_nonneg.mpr (one_div_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le (hG l)))
      exact mul_nonneg hcoef hsum

/-- **A stoichiometric conserved quantity makes one steady-state equation redundant.** Let
$\iota$ index finitely many states and $\rho$ finitely many fluxes, let
$S \in \mathbb R^{\iota \times \rho}$ be a real matrix, $k \in \mathbb R^\rho$ a vector of flux
parameters and, for each flux $l$, $G_l(x, q)$ a real number depending on the state
$x \in \mathbb R^\iota$ and on a fixed value $q$ of the additional parameters, and write
$f_i(x) = \sum_{l \in \rho} S_{il}\,k_l\,G_l(x, q)$ for the vector field of
$\dot x = S\,F(x, p)$ with fluxes $F_l = k_l\,G_l(x, q)$ and $p = (k, q)$. Let
$w \in \mathbb R^\iota$ be a vector with $\sum_{i \in \iota} w_i\,S_{il} = 0$ for every flux $l$
(the coefficient vector of a linear conserved quantity $w \cdot x$ obtained from the
stoichiometry), and let $c \in \iota$ with $w_c \ne 0$. At every $x \in \mathbb R^\iota$, if
$f_i(x) = 0$ for every $i \ne c$, then $f_c(x) = 0$ as well.

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2, Definition 5
and the paragraph after it; §2.5, Eqs. (14)–(15)) (not read; unverified)][rosenblatt2016customized],
which states there that each conserved quantity lowers by one the count of independent
steady-state equations and that the equation of a state occurring in it can be dropped (§2.2,
Definition 5 and the paragraph after it) (not read; unverified), and gives the conserved
quantities $w \cdot x$ of the vanishing rows of $M S$ (§2.5, Eqs. (14)–(15))
(not read; unverified); the form for any real matrix $S$ and any real functions $G_l$ is derived
here. -/
theorem fluxField_eq_zero_of_vecMul_eq_zero [Fintype ι] [Fintype ρ] {S : Matrix ι ρ ℝ}
    {w : ι → ℝ} (hw : w ᵥ* S = 0) {c : ι} (hc : w c ≠ 0) (k : ρ → ℝ)
    (G : ρ → (ι → ℝ) → Q → ℝ) (q : Q) (x : ι → ℝ)
    (h : ∀ i, i ≠ c → fluxField S k G q x i = 0) : fluxField S k G q x = 0 := by
  have hdot : w ⬝ᵥ fluxField S k G q x = 0 := by
    rw [fluxField, Matrix.dotProduct_mulVec, hw, zero_dotProduct]
  have hsingle : w ⬝ᵥ fluxField S k G q x = w c * fluxField S k G q x c := by
    rw [dotProduct, Finset.sum_eq_single c (fun i _ hi => by rw [h i hi, mul_zero]) (by simp)]
  have hc' : fluxField S k G q x c = 0 :=
    (mul_eq_zero.mp (hsingle ▸ hdot)).resolve_left hc
  funext i
  by_cases hi : i = c
  · rw [hi, hc', Pi.zero_apply]
  · rw [h i hi, Pi.zero_apply]

/-- **The linear conserved quantities from the stoichiometry.** Let $\iota$ index finitely many
states, $N$ of them, and $\rho$ finitely many fluxes, and let $S \in \mathbb R^{\iota \times \rho}$
be a real matrix, the stoichiometry matrix of the model $\dot x = S\,F(x, p)$ with fluxes
$F_l = k_l\,G_l(x, q)$, flux parameters $k \in \mathbb R^\rho$, additional parameters $q$ and
$p = (k, q)$. The vectors $w \in \mathbb R^\iota$ with $\sum_{i \in \iota} w_i\,S_{il} = 0$ for
every flux $l$, that is the kernel of the transpose $S^{\mathsf T}$, form a subspace of dimension
$N - \operatorname{rank} S$; and for each such $w$ the linear function $w \cdot x$ is a conserved
quantity of every such model: for all $k$, all real functions $G_l$, every $q$ and every
$x \in \mathbb R^\iota$, its derivative $w \cdot S\,F(x, p)$ along the vector field is $0$.

Source: [M. Rosenblatt, J. Timmer and D. Kaschek, *Customized steady-state constraints for
parameter estimation in non-linear ordinary differential equation models* (§2.2, Definition 5;
§2.5, Eqs. (14)–(15)) (not read; unverified)][rosenblatt2016customized], which states there that
the conserved quantities derived from the stoichiometry matrix number $N - R_S$, with $R_S$ the
rank of $S$ (§2.2, Definition 5) (not read; unverified); the form for any real matrix $S$ is
derived here. -/
theorem finrank_ker_transpose_mulVecLin_eq [Fintype ι] [Fintype ρ]
    (S : Matrix ι ρ ℝ) :
    Module.finrank ℝ (LinearMap.ker Sᵀ.mulVecLin) = Fintype.card ι - S.rank ∧
    (∀ w, w ∈ LinearMap.ker Sᵀ.mulVecLin ↔ w ᵥ* S = 0) ∧
    ∀ w, w ᵥ* S = 0 → ∀ (k : ρ → ℝ) (G : ρ → (ι → ℝ) → Q → ℝ) (q : Q) (x : ι → ℝ),
      w ⬝ᵥ fluxField S k G q x = 0 := by
  classical
  refine ⟨?_, fun w => ?_, fun w hw k G q x => ?_⟩
  · have hrn := LinearMap.finrank_range_add_finrank_ker Sᵀ.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose] at hrn
    omega
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  · rw [fluxField, Matrix.dotProduct_mulVec, hw, zero_dotProduct]

end Domains.Biology.Dynamics.SteadyStateGraphs
