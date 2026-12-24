# Poisson construction of finite Markov chains by random maps

Let $S$ be a nonempty finite set with the discrete σ-algebra. Let $\mathcal M$ be a set of maps from $S$ to itself and give each $m\in\mathcal M$ a nonnegative real rate $r_m$. Take a Poisson random measure on $\mathcal M\times\mathbb R$ with intensity

$$\rho(\{m\}\times B)=r_m\,\operatorname{Leb}(B)$$

for bounded Borel sets $B\subseteq\mathbb R$, and an independent initial state $X_0$ with law $\pi$ on $S$.

Almost surely the event times are distinct and every bounded time interval contains only finitely many events. For $t\ge 0$, let $m_1,\ldots,m_k$ be the maps at the events in $(0,t]$, in increasing order of time. Set

$$X_t=(m_k\circ\cdots\circ m_1)(X_0),$$

using the identity for the empty composition. A map may fix the current state. If all rates vanish, including when $\mathcal M$ is empty, the path is almost surely constant.

Then $X$ is a time-homogeneous Markov chain with right-continuous, piecewise constant paths. Its rate matrix $Q$ acts on every $f:S\to\mathbb R$ by

$$Qf(x)=\sum_{m\in\mathcal M}r_m\bigl(f(m(x))-f(x)\bigr).$$

Its law on $S^{[0,\infty)}$ with the coordinate σ-algebra is the finite-chain path law with initial distribution $\pi$ and transition matrices $P_t=e^{tQ}$. In particular, for $0=t_0<t_1<\cdots<t_n$ and $x_0,\ldots,x_n\in S$,

$$\mathbb P(X_{t_i}=x_i\text{ for }0\le i\le n)=\pi(x_0)\prod_{i=1}^n P_{t_i-t_{i-1}}(x_{i-1},x_i).$$

## Depends on

- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Rate matrix](rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a finite chain](the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Finite-chain path law with a random start](stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md)

## Proof depends on

- [Kolmogorov backward equation for the matrix exponential](the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-backward.md)
- [Finite-dimensional distributions of the chain from a fixed state](finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Sources

- J. M. Swart, [*A Course in Interacting Particle Systems*](https://arxiv.org/abs/1703.10007v1), lecture notes, arXiv:1703.10007v1 (2017), §2.1, Lemma 2.2 (simplicity), §2.2, (2.3)–(2.5) and the uniqueness statement on p. 31 (path law), and §2.3, (2.7)–(2.11), Proposition 2.5 (composition and generator).
