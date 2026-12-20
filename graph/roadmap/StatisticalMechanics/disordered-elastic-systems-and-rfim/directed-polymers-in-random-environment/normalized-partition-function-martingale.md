# Normalized partition-function martingale and zero–one dichotomy

The normalized directed-polymer partition function $W_n(\beta)$ is a strictly positive mean-one martingale that converges almost surely to a limit $W_\infty(\beta)$ obeying a Kolmogorov zero–one law: either $W_\infty(\beta) > 0$ a.s. (weak disorder) or $W_\infty(\beta) = 0$ a.s. (strong disorder).

Let $d \ge 1$ and $\beta \ge 0$, let $(\omega(i, x))_{i \ge 1,\, x \in \mathbb{Z}^d}$ be an i.i.d. environment with $\lambda(\beta) = \log \mathbb{E}[e^{\beta \omega(1, 0)}] < \infty$, and let $\mathcal{F}_n := \sigma(\omega(i, x) : 1 \le i \le n,\, x \in \mathbb{Z}^d)$ be the natural filtration of the environment up to time $n$ (with $\mathcal{F}_0 = \{\emptyset, \Omega\}$).

**Theorem (Bolthausen, 1989; Comets–Shiga–Yoshida, 2003).**

1. (Positive martingale and a.s. convergence.) The sequence $(W_n(\beta))_{n \ge 0}$ is a strictly positive martingale with respect to $(\mathcal{F}_n)_{n \ge 0}$ satisfying $\mathbb{E}[W_n(\beta)] = 1$ for all $n \ge 0$. Consequently, there exists an integrable random variable $W_\infty(\beta) \ge 0$ with $\mathbb{E}[W_\infty(\beta)] \le 1$ such that

$$
W_\infty(\beta) = \lim_{n \to \infty} W_n(\beta) \qquad \mathbb{P}\text{-almost surely}.
$$

2. (Zero–one dichotomy.) The event $\{W_\infty(\beta) > 0\}$ belongs to the tail $\sigma$-algebra of the i.i.d. time slices $(\omega(i, \cdot))_{i \ge 1}$, and therefore

$$
\mathbb{P}\bigl(W_\infty(\beta) > 0\bigr) \in \{0, 1\}.
$$

3. (Phase regimes and monotonicity.) By definition, *weak disorder* holds if $\mathbb{P}(W_\infty(\beta) > 0) = 1$ (equivalently $(W_n(\beta))_{n \ge 0}$ is uniformly integrable and $\mathbb{E}[W_\infty(\beta)] = 1$), and *strong disorder* holds if $\mathbb{P}(W_\infty(\beta) = 0) = 1$. Moreover, there exists a critical inverse temperature $\beta_c \in [0, \infty]$ such that weak disorder holds for $0 \le \beta < \beta_c$ and strong disorder holds for $\beta > \beta_c$.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): normalized partition function $W_n(\beta)$ of the lattice directed polymer
- [Martingales, submartingales and supermartingales](../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md): discrete-time martingale with respect to a filtration

## Proof depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): multiplicative step-by-step increment identity for $W_n(\beta)$
- [Martingale almost-sure convergence theorem](../../../Probability/martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md): almost-sure convergence of nonnegative $L^1$-bounded martingales
- [Kolmogorov's zero–one law for independent σ-algebras](../../../Probability/foundations/independence-and-zero-one-laws/kolmogorov-s-zero-one-law/measure-zero-or-one-of-measurable-set-li.md): Kolmogorov zero–one law applied to the tail event $\{W_\infty(\beta) > 0\}$

## Sources

- E. Bolthausen, "A note on the diffusion of directed polymers in a random environment", *Communications in Mathematical Physics* 123 (1989), 529–534, Lemma 1, [doi:10.1007/BF01218584](https://doi.org/10.1007/BF01218584).
- F. Comets, T. Shiga, and N. Yoshida, "Directed polymers in a random environment: path localization and strong disorder", *Bernoulli* 9 (2003), 705–723, Proposition 2.1, [doi:10.3150/bj/1066223275](https://doi.org/10.3150/bj/1066223275).
- F. Comets, *Directed Polymers in Random Environments*, LNM 2175, Springer, 2017, Proposition 3.1 and Theorem 3.2, [doi:10.1007/978-3-319-50487-2](https://doi.org/10.1007/978-3-319-50487-2).
