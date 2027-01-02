/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialLocalSearch

/-!
# PLS reductions and tight PLS reductions

A PLS reduction from one polynomial local search problem (`PLSProblem`) to another is a pair of
polynomial-time maps: one sends instances to instances, and the other sends each feasible
solution of the image of an instance back to a feasible solution of that instance, local optima
to local optima. It asks more than `PLSRed`, which constrains only the images of local optima.
A tight PLS reduction also keeps, for each instance, a set of feasible solutions of its image
that contains every local optimum, is mapped onto the feasible solutions of the instance with
preimages computable in polynomial time, and across which improving paths shrink to at most one
improving step.

## Conventions

- An instance of a problem `P` is a string `x` with `P.valid x = true`; its feasible solutions
  are the `s` with `P.feasible x s = true`, and its local optima the `s` with
  `P.solutions x s = true`.
- The improvement step of `x` from `s` is `P.improve (x, s)`, as for `PLSProblem`; an improving
  path is `q : ℕ → List Bool` with each `q (i + 1)` the improvement step from `q i`, `i < k`.
- The maps $\phi$, $\psi$, $\chi$ are `f`, `g`, `h`, and $\mathcal{R}_I$ is `R x`.

## References

* [D. S. Johnson, C. H. Papadimitriou and M. Yannakakis,
  *How Easy Is Local Search?*][johnson1988localsearch] (not read; unverified).

* A. A. Schäffer and M. Yannakakis, *Simple Local Search Problems that are Hard to Solve*,
  SIAM Journal on Computing 20(1) (1991) (not read; unverified).
-/

public section

set_option autoImplicit false

namespace Cslib.SearchProblemsWanted

open Cslib.Complexity

/-- **PLS reduction.** Let $P$ and $Q$ be polynomial local search problems. A pair of
polynomial-time maps $(\phi, \psi)$, where $\phi$ sends strings to strings and $\psi$ sends
pairs of strings to strings, is a *PLS reduction* from $P$ to $Q$ if for every instance $I$ of
$P$ the string $\phi(I)$ is an instance of $Q$, the string $\psi(I, s)$ is a feasible solution
of $I$ for every feasible solution $s$ of $\phi(I)$, and $\psi(I, s)$ is a local optimum of $I$
whenever $s$ is a local optimum of $\phi(I)$. A local optimum of an instance is a feasible
solution at which its improvement step stops.

Source: as defined on the repository page
[PLS reduction and tight PLS reduction](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/GameTheory/noncooperative-games/atomic-congestion-games-with-affine-delays/pls-hardness-of-pure-equilibria-in-congestion-games/pls-reduction-and-tight-reduction.md),
which credits [D. S. Johnson, C. H. Papadimitriou and M. Yannakakis, *How Easy Is Local
Search?*][johnson1988localsearch] (not read; unverified) and A. A. Schäffer and M. Yannakakis,
*Simple Local Search Problems that are Hard to Solve*, SIAM Journal on Computing 20(1) (1991)
(not read; unverified). -/
def IsPLSReduction (P Q : PLSProblem) (f : List Bool → List Bool)
    (g : List Bool × List Bool → List Bool) : Prop :=
  IsPolyTime f ∧ IsPolyTime g ∧ ∀ x, P.valid x = true →
    Q.valid (f x) = true ∧
      (∀ s, Q.feasible (f x) s = true → P.feasible x (g (x, s)) = true) ∧
      ∀ s, Q.solutions (f x) s = true → P.solutions x (g (x, s)) = true

-- The defining conditions of a PLS reduction. The definition is not exposed, so other modules
-- and the tests go through this characterization.
theorem isPLSReduction_iff {P Q : PLSProblem} {f : List Bool → List Bool}
    {g : List Bool × List Bool → List Bool} :
    IsPLSReduction P Q f g ↔ IsPolyTime f ∧ IsPolyTime g ∧ ∀ x, P.valid x = true →
      Q.valid (f x) = true ∧
        (∀ s, Q.feasible (f x) s = true → P.feasible x (g (x, s)) = true) ∧
        ∀ s, Q.solutions (f x) s = true → P.solutions x (g (x, s)) = true :=
  Iff.rfl

/-- **Tight PLS reduction.** Let $(\phi, \psi)$ be a PLS reduction from a polynomial local search
problem $P$ to a polynomial local search problem $Q$. It is *tight* if there are a set
$\mathcal{R}_I$ of strings for each instance $I$ of $P$ and a polynomial-time map $\chi$ from
pairs of strings to strings with the following properties for every instance $I$ of $P$. Every
element of $\mathcal{R}_I$ is a feasible solution of $\phi(I)$, and every local optimum of
$\phi(I)$ lies in $\mathcal{R}_I$. For every feasible solution $p$ of $I$, the string
$\chi(I, p)$ lies in $\mathcal{R}_I$ and $\psi(I, \chi(I, p)) = p$; that is, $\psi(I, \cdot)$
maps $\mathcal{R}_I$ onto the feasible solutions of $I$, with preimages computed in polynomial
time.
For every improving path $q_0, \dots, q_k$ of $\phi(I)$ with $q_0, q_k \in \mathcal{R}_I$ and
$q_i \notin \mathcal{R}_I$ for $0 < i < k$, either $\psi(I, q_0) = \psi(I, q_k)$ or
$\psi(I, q_k)$ is the improvement step of $I$ from $\psi(I, q_0)$: the path is mapped to an
improving path of $I$ with at most one step. Here an improving path of an instance is a finite
sequence $q_0, \dots, q_k$ of strings, $k \ge 0$, in which each $q_{i+1}$ is the improvement
step of the instance from $q_i$.

Source: as defined on the repository page
[PLS reduction and tight PLS reduction](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/GameTheory/noncooperative-games/atomic-congestion-games-with-affine-delays/pls-hardness-of-pure-equilibria-in-congestion-games/pls-reduction-and-tight-reduction.md),
which credits [D. S. Johnson, C. H. Papadimitriou and M. Yannakakis, *How Easy Is Local
Search?*][johnson1988localsearch] (not read; unverified) and A. A. Schäffer and M. Yannakakis,
*Simple Local Search Problems that are Hard to Solve*, SIAM Journal on Computing 20(1) (1991)
(not read; unverified). -/
def IsTightPLSReduction (P Q : PLSProblem) (f : List Bool → List Bool)
    (g : List Bool × List Bool → List Bool) : Prop :=
  IsPLSReduction P Q f g ∧
    ∃ (R : List Bool → Set (List Bool)) (h : List Bool × List Bool → List Bool),
      IsPolyTime h ∧ ∀ x, P.valid x = true →
        (∀ q ∈ R x, Q.feasible (f x) q = true) ∧
        (∀ q, Q.solutions (f x) q = true → q ∈ R x) ∧
        (∀ p, P.feasible x p = true → h (x, p) ∈ R x ∧ g (x, h (x, p)) = p) ∧
        ∀ (q : ℕ → List Bool) (k : ℕ),
          (∀ i < k, Q.improve (f x, q i) = some (q (i + 1))) →
          q 0 ∈ R x → q k ∈ R x → (∀ i, 0 < i → i < k → q i ∉ R x) →
            g (x, q 0) = g (x, q k) ∨ P.improve (x, g (x, q 0)) = some (g (x, q k))

-- The defining conditions of a tight PLS reduction. The definition is not exposed, so other
-- modules and the tests go through this characterization.
theorem isTightPLSReduction_iff {P Q : PLSProblem} {f : List Bool → List Bool}
    {g : List Bool × List Bool → List Bool} :
    IsTightPLSReduction P Q f g ↔ IsPLSReduction P Q f g ∧
      ∃ (R : List Bool → Set (List Bool)) (h : List Bool × List Bool → List Bool),
        IsPolyTime h ∧ ∀ x, P.valid x = true →
          (∀ q ∈ R x, Q.feasible (f x) q = true) ∧
          (∀ q, Q.solutions (f x) q = true → q ∈ R x) ∧
          (∀ p, P.feasible x p = true → h (x, p) ∈ R x ∧ g (x, h (x, p)) = p) ∧
          ∀ (q : ℕ → List Bool) (k : ℕ),
            (∀ i < k, Q.improve (f x, q i) = some (q (i + 1))) →
            q 0 ∈ R x → q k ∈ R x → (∀ i, 0 < i → i < k → q i ∉ R x) →
              g (x, q 0) = g (x, q k) ∨ P.improve (x, g (x, q 0)) = some (g (x, q k)) :=
  Iff.rfl

end Cslib.SearchProblemsWanted
