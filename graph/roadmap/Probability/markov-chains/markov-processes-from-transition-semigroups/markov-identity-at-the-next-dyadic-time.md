# Markov identity at the next dyadic time

Let $E$ be a compact metric space and $(T_t)_{t\ge 0}$ a strongly continuous semigroup of positive
linear contractions on $C(E,\mathbb R)$ with $T_0=I$ and $T_t1=1$. Let $X$ be the coordinate process
under its càdlàg Markov law $Q_\nu$ with Borel probability starting law $\nu$. Write
$\mathcal F_s=\sigma(X_u:0\le u\le s)$ and $\mathcal F_s^+=\bigcap_{v>s}\mathcal F_v$.

Let $\tau$ be an almost surely finite stopping time for $(\mathcal F_s^+)$ and let
$A\in\mathcal F_\tau^+$, so $A$ is a path event with $A\cap\{\tau\le s\}\in\mathcal F_s^+$ for
all $s\ge 0$. For each integer $n\ge 1$, let $\tau_n$ be the first grid point **strictly after** $\tau$:

$$
\tau_n=2^{-n}\bigl(\lfloor 2^n\tau\rfloor+1\bigr)
\quad\text{on }\{\tau<\infty\},\qquad \tau_n=\infty\quad\text{otherwise}.
$$

For every $t\ge 0$ and $f\in C(E,\mathbb R)$,

$$
\int_A f(X_{\tau_n+t})\,dQ_\nu=\int_A (T_t f)(X_{\tau_n})\,dQ_\nu .
$$

Use any fixed state for evaluations at infinity.

## Depends on

- [Càdlàg path law of a compact Feller semigroup](cadlag-path-law-of-a-compact-feller-semigroup.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Lebesgue integral over a measurable set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Kernel of a positive operator represents it on continuous functions](integral-markov-kernel-of-positive-opera.md)
- [Integrating a conditional expectation over a conditioning event](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)

## Proof

Each $\tau_n$ is a stopping time for the original filtration, with
$\mathcal F_\tau^+\subseteq\mathcal F_{\tau_n}$. Indeed, at a positive grid point $s$ the event
$\{\tau_n\le s\}$ is $\{\tau<s\}$. Its intersection with $A$ is the union of
$A\cap\{\tau\le r\}$ over rational $0\le r<s$, each in $\mathcal F_r^+\subseteq\mathcal F_s$.
Between grid points the event is unchanged from the preceding grid point, and at zero it is empty.

Thus $A\cap\{\tau_n=s\}$ belongs to $\mathcal F_s$ at each possible finite value $s$. On that
piece integrate the deterministic-time Markov identity for $f(X_{s+t})$ given $\mathcal F_s$.
Summing over the grid gives the formula: both integrands are bounded and the pieces cover $A$
up to the null event where $\tau$ is infinite.

## Sources

- Rui Dong, [*Feller Processes and Semigroups*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture27.pdf), Berkeley Stat 205B, Lecture 27 (Spring 2003), Definitions 27.3 and 27.12 and the proof of Theorem 27.13, pp. 3, 6–7, with the single observation $f(X_t)$.
- James W. Pitman, notes by Donghui Yan, [*The Strong Markov Property*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture16.pdf), Berkeley Stat 205B, Lecture 16 (Spring 2003), pp. 1–3, for the stopping-time convention, strict discretization and countable decomposition.
