# Drift comparison up to a stopping time

Let $(X_n)_{n\ge 0}$ be a discrete-time Markov chain on a nonempty countable set $S$ with transition matrix $P$. Let $V,f,g:S\to[0,\infty)$ satisfy

$$
\sum_{y\in S} P(x,y)V(y) + f(x) \le V(x) + g(x) \qquad (x\in S).
$$

For every starting state $x\in S$ and every stopping time $T$ for the natural filtration of the chain,

$$
E_x\!\left[\sum_{0\le k<T} f(X_k)\right]
\le V(x) + E_x\!\left[\sum_{0\le k<T} g(X_k)\right].
$$

Here $E_x$ denotes expectation with $X_0=x$. The sums are zero for $T=0$ and are nonnegative series for $T=\infty$; the expectations take values in $[0,\infty]$.

## Depends on

- [Markov chain construction](../construction-of-markov-chains/markov-chain-construction.md): path law.
- [Step mean](step-mean.md): one-step expectation.
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md): stopping time.

## Proof depends on

- [Markov property, set-integral form](../markov-and-strong-markov-properties/markov-set-integral-shift.md): one-step conditioning.
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): nonnegative limits.

## Sources

- [S. Meyn, *Representations and Foster–Lyapunov criteria for stability*, ECE 555 lecture notes, University of Florida (2008), Theorem 3.2 (Comparison Theorem), p. 14][meyn2008representations] (not read; unverified).

[meyn2008representations]: https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Courses/ECE555-2011/555media/Sept10-Representations.pdf
