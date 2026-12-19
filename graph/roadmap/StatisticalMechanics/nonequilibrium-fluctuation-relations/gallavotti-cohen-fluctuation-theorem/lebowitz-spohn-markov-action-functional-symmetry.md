# Lebowitz–Spohn fluctuation symmetry for Markov action functionals

For an irreducible finite-state continuous-time Markov process with microreversibly paired jumps, the scaled cumulant generating function $e(\lambda)$ of the path action functional satisfies $e(\lambda) = e(1 - \lambda)$, implying the Gallavotti–Cohen LDP symmetry of its rate function.

Let $\Omega$ be a finite nonempty state space and let $k(\sigma, \sigma') \ge 0$ ($\sigma \neq \sigma'$) be the jump rates of an irreducible continuous-time Markov chain $(X_t)_{t \ge 0}$ satisfying microscopic support symmetry: $k(\sigma, \sigma') > 0 \iff k(\sigma', \sigma) > 0$. Along a trajectory $\omega = (X_s)_{0 \le s \le t}$ with jump times $0 < t_1 < \cdots < t_n < t$, define the *Lebowitz–Spohn action functional* (medium entropy production)

$$
W(t) = \sum_{j=1}^{n} \log \frac{k(X_{t_j^-}, X_{t_j})}{k(X_{t_j}, X_{t_j^-})}.
$$

For $\lambda \in \mathbb{R}$, define the tilted matrix $L(\lambda)$ with entries

$$
L(\lambda)_{\sigma, \sigma'} = k(\sigma, \sigma')^{1 - \lambda}\, k(\sigma', \sigma)^\lambda \quad (\sigma \neq \sigma'),
\qquad
L(\lambda)_{\sigma, \sigma} = -\sum_{\sigma' \neq \sigma} k(\sigma, \sigma').
$$

**Theorem (Lebowitz–Spohn, 1999).**

1. (Generating-function symmetry.) For every $\lambda \in \mathbb{R}$, the scaled cumulant generating function

$$
e(\lambda) := -\lim_{t \to \infty} \frac{1}{t} \log \mathbb{E}\big[e^{-\lambda W(t)}\big]
$$

exists independently of the initial state, equals minus the unique Perron–Frobenius eigenvalue of $L(\lambda)$, is smooth and concave in $\lambda$, and satisfies

$$
e(\lambda) = e(1 - \lambda) \qquad \text{for all } \lambda \in \mathbb{R},
$$

because $L(1 - \lambda) = L(\lambda)^\top$ has identical spectrum.

2. (Gallavotti–Cohen LDP symmetry.) The time-averaged action $W(t) / t$ satisfies an LDP with convex rate function $\hat{e}(w) = \sup_{\lambda \in \mathbb{R}} (e(\lambda) - \lambda w)$ obeying

$$
\hat{e}(-w) - \hat{e}(w) = w \qquad \text{for all } w \in \mathbb{R} \text{ with } \hat{e}(w) < \infty.
$$

## Depends on

- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md): the rate matrix of the chain with rates $k$
- [Path law of a finite continuous-time Markov chain with a random start](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md): the path law under which $\mathbb{E}[e^{-\lambda W(t)}]$ is taken
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md): the Perron root $r(\lambda)$ of the nonnegative irreducible matrix $L(\lambda) + cI$, for $c > \max_\sigma \sum_{\sigma' \ne \sigma} k(\sigma, \sigma')$, so that $e(\lambda) = c - r(\lambda)$
- [Large deviation principle for a sequence of measures](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md): large deviation principle for $W(t)/t$

## Proof depends on

- [Feynman–Kac formula for the generating function of chord currents](../current-fluctuation-theorems/feynman-kac-formula-for-the-generating-function-of-chord-currents.md): Feynman–Kac relation between $\mathbb{E}[e^{-\lambda W(t)}]$ and $e^{t L(\lambda)}$
- [Gärtner–Ellis theorem (differentiable case)](../../../Probability/large-deviations/satisfies-ldp-of-tendsto-scaled-cgf.md): the large deviation principle for $W(t)/t$ from $e(\lambda)$, and Legendre duality from $e(\lambda) = e(1 - \lambda)$ to $\hat{e}(-w) - \hat{e}(w) = w$

## Background

- [Fluctuation theorem for currents via Schnakenberg cycles](../current-fluctuation-theorems/fluctuation-theorem-for-currents-via-schnakenberg-cycles-andrieux-gasp.md): the Schnakenberg-cycle fluctuation theorem for Markov jump currents
- [Crooks fluctuation theorem for work between equilibrium ensembles](../jarzynski-and-crooks-relations/crooks-fluctuation-theorem.md): finite-time driven Markov work fluctuation theorem (Crooks)
- [Jarzynski equality for the isolated system](../../../Biology/not-yet-classified/jarzynski-equality/jarzynski.md): Hamiltonian Jarzynski work equality

## Sources

- J. L. Lebowitz and H. Spohn, "A Gallavotti–Cohen-type symmetry in the large deviation functional for stochastic dynamics", *Journal of Statistical Physics* 95 (1999), 333–365, §2.1, equations (2.7)–(2.12) (numbering of arXiv:cond-mat/9811220), [doi:10.1023/A:1004589714161](https://doi.org/10.1023/A:1004589714161).
