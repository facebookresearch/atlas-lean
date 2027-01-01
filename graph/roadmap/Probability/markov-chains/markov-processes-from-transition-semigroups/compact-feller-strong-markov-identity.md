# Strong Markov identity for a compact Feller process

Let $E$ be a compact metric space and $(T_t)_{t\ge 0}$ a strongly continuous semigroup of positive
linear contractions on $C(E,\mathbb R)$ with $T_0=I$ and $T_t1=1$. Write $K_t$ for its Markov
kernels, so $T_tg(x)=\int_E g(y)\,K_t(x,dy)$ for continuous $g$. Fix a Borel probability measure
$\nu$ on $E$. Let $X$ be the coordinate process under the corresponding càdlàg path law $Q_\nu$
with initial distribution $\nu$.

Then $X$ is strong Markov for the right-continuous natural filtration
$\mathcal F_s^+=\bigcap_{v>s}\sigma(X_u:0\le u\le v)$. For every almost surely finite
$[0,\infty]$-valued stopping time $\tau$ of this filtration, every $t\ge 0$ and every bounded
Borel function $f:E\to\mathbb R$,

$$
\mathbb E_{Q_\nu}\bigl[f(X_{\tau+t})\mid\mathcal F_\tau^+\bigr]
=\int_E f(y)\,K_t(X_\tau,dy)\qquad Q_\nu\text{-almost surely}.
$$

Here $\mathcal F_\tau^+$ consists of the measurable path events $A$ for which
$A\cap\{\tau\le s\}\in\mathcal F_s^+$ for every $s\ge 0$. Use any fixed state on $\{\tau=\infty\}$
for the stopped coordinates.

## Depends on

- [Markov kernel of a positive unital operator](markov-kernel-of-positive-operator.md)
- [Càdlàg path law of a compact Feller semigroup](cadlag-path-law-of-a-compact-feller-semigroup.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Markov identity at the next dyadic time](markov-identity-at-the-next-dyadic-time.md)
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Finite measures are determined by integrals of bounded continuous functions](../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Proof

Let $\tau_n$ be the first point of the grid of mesh $2^{-n}$ strictly after $\tau$, with infinity
unchanged. Then $\tau_n\downarrow\tau$. For each $s\ge 0$, splitting over the grid up to $s$ and
the event $\{\tau_n>s\}$ shows that $X_{\tau_n\wedge s}$ is $\mathcal F_s^+$-measurable.
Right continuity gives the same for $X_{\tau\wedge s}$. On $\{\tau\le s\}$ this is $X_\tau$,
so $X_\tau$ is $\mathcal F_\tau^+$-measurable. Likewise $X_{\tau+t}$ is measurable on path space:
it is the pointwise limit of $X_{\tau_n+t}$, each measurable by splitting over the countably
many values of $\tau_n$.

Fix $A\in\mathcal F_\tau^+$. For continuous $g$, apply the dyadic identity on $A$.
Right continuity of the paths and continuity of both $g$ and $T_tg$ give convergence of the
integrands at $\tau_n+t$ and $\tau_n$, respectively. Both are bounded by $\|g\|_\infty$.
Dominated convergence therefore gives equal integrals of $g$ against the two finite measures

$$
B\longmapsto Q_\nu(A\cap\{X_{\tau+t}\in B\}),\qquad
B\longmapsto \int_A K_t(X_\tau,B)\,dQ_\nu
$$

on the Borel sets of $E$. Continuous tests determine these measures, so their integrals agree
also for bounded Borel $f$. This gives the defining integral identity on every $A$ for the
$\mathcal F_\tau^+$-measurable kernel integral in the statement.

## Sources

- Rui Dong, [*Feller Processes and Semigroups*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture27.pdf), Berkeley Stat 205B, Lecture 27 (Spring 2003), pp. 1, 3–4 and 6–7, Definitions 27.3 and 27.12 and Theorem 27.13 with its proof. This is the compact, conservative case with the path variable $f(X_t)$.
- James W. Pitman, notes by Donghui Yan, [*The Strong Markov Property*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture16.pdf), Berkeley Stat 205B, Lecture 16 (Spring 2003), pp. 1–3, for the stopped σ-field and approximation from above.
- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658), Wiley (1986), Chapter 4, Theorem 2.7 (not read; unverified).
