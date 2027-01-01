# Obedience margins in standard equality form

Let a finite game have players $i=1,\ldots,n$, nonempty finite strategy sets $S_i$, profile set $S=\prod_i S_i$ and rational payoffs $u_i:S\to\mathbb Q$. Write $S_{-i}=\prod_{h\ne i}S_h$ and let $(j,t)$ insert $j\in S_i$ into the opponents' profile $t\in S_{-i}$ at coordinate $i$. Use costs $c_i=-u_i$ and zero error.

A real vector $x=(x_s)_{s\in S}$ is a correlated equilibrium if and only if it extends to a nonnegative solution $(x,z)$ of the following linear system:

$$
\sum_{s\in S}x_s=1,\qquad
\sum_{t\in S_{-i}} x_{(j,t)}\bigl(u_i(j,t)-u_i(k,t)\bigr)-z_{ijk}=0
\quad(i=1,\ldots,n;\ j,k\in S_i).
$$

The extension is unique when it exists. The variable $z_{ijk}$ is the unconditional payoff margin for obeying recommendation $j$ rather than switching to $k$. The system includes the diagonal pairs and recommendations of probability zero; both give zero margins.

In profile coordinates the feasible set is a nonempty convex rational polytope: the probability simplex cut out by $\sum_i |S_i|^2$ linear inequalities, counted with these redundant rows. With no players, the empty profile has mass one and there are no margins.

## Depends on

- [Explicit finite game with rational payoffs](../explicit-game.md), for the strategies and payoffs.
- [Distribution on strategy profiles](../no-regret-dynamics/is-distribution.md), for the simplex constraints.
- [Correlated equilibrium](is-correlated-eq.md), at zero error.
- [Rational obedience constraints](../../not-yet-classified/part-02/correlated-equilibrium-lptests/region.md), for the inequalities in the profile coordinates.
- [Gain from a switched recommendation](switch-gain.md), whose expected value is the negative of the corresponding margin.

## Proof depends on

- [Correlated-equilibrium sums over a recommendation](sum-mul-switch-gain.md), for the row indexed by $(i,j,k)$.
- [All-map to one-switch, at the same error](../regret-and-empirical-equilibria/is-correlated-eq-of-is-switching-correla.md), at zero error.
- [One-switch to all-map, with the factor `|Sᵢ|`](../regret-and-empirical-equilibria/is-switching-correlated-eq-of-is-correla.md), at zero error for the converse.
- [The set of correlated equilibria is convex](convex-set-of-is-correlated-eq.md), for convexity.
- [The set of correlated equilibria is compact](is-compact-set-of-is-correlated-eq.md), for boundedness of the profile coordinates.
- [Nash's theorem](../nash-s-theorem/exists-is-mixed-nash.md), for existence of a mixed equilibrium.
- [Mixed Nash equilibria are correlated equilibria](is-correlated-eq-product-dist-of-is-mixe.md), for a feasible distribution.

## Expansion

The missing results are the switch-gain identity for the margins and the bijection between feasible solutions and correlated equilibria, including diagonal switches and recommendations of probability zero.

## Sources

- T. Roughgarden, [*From External Regret to Swap Regret and the Minimax Theorem*](https://theory.stanford.edu/~tim/f13/l/l18.pdf), Stanford CS364A, Lecture 18, 20 November 2013, §1, p. 1, the switching-function condition following Remark 1.1. The equality-form characterization and uniqueness of the slack extension are derived here, not stated in the lecture.
- A. X. Jiang and K. Leyton-Brown, [*Polynomial-time Computation of Exact Correlated Equilibrium in Compact Games*](https://arxiv.org/abs/1011.0253v1), arXiv:1011.0253v1, §1 and §2, Definition 2.1 and constraints (1) and (2) (not read; unverified).
- A. X. Jiang and K. Leyton-Brown, *Polynomial-time computation of exact correlated equilibrium in compact games*, *Games and Economic Behavior* 91 (2015), 347–359 (not read; unverified).
