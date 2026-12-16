# Bolthausen's L² weak-disorder regime in d ≥ 3

In dimensions $d \ge 3$, transience of the difference of two independent simple random walks implies that $W_n(\beta)$ is bounded in $L^2$ for sufficiently small $\beta > 0$, establishing a strictly positive weak-disorder phase $\beta_c \ge \beta_{L^2} > 0$.

Let $d \ge 3$, let $S$ and $S'$ be two independent simple symmetric nearest-neighbor random walks on $\mathbb{Z}^d$ started at $0$ under $P_0^{\otimes 2}$, and let

$$
\pi_d := P_0^{\otimes 2}\bigl(\exists n \ge 1 : S_n = S'_n\bigr) \in (0, 1)
$$

be the strictly sub-unit return probability of the transient difference walk $S_n - S'_n$ to $0$. Let $\omega$ be an i.i.d. environment with $\lambda(\beta) = \log \mathbb{E}[e^{\beta \omega(1, 0)}] < \infty$ for all $\beta \in \mathbb{R}$.

**Theorem (Bolthausen, 1989; Imbrie–Spencer, 1988).**

1. (Exact second-moment identity.) For every $n \ge 1$ and $\beta \ge 0$,

$$
\mathbb{E}\bigl[W_n(\beta)^2\bigr] = E_0^{\otimes 2}\biggl[\exp\biggl(\bigl(\lambda(2\beta) - 2\lambda(\beta)\bigr) \sum_{i=1}^{n} \mathbf{1}\{S_i = S'_i\}\biggr)\biggr].
$$

2. (Sharp $L^2$-boundedness threshold.) Writing $N_\infty := \sum_{i=1}^{\infty} \mathbf{1}\{S_i = S'_i\}$ for the total number of collisions of $S$ and $S'$, the random variable $N_\infty$ is geometric with $\mathbb{P}(N_\infty = k) = (1 - \pi_d) \pi_d^k$ for $k \ge 0$. Consequently,

$$
\sup_{n \ge 0} \mathbb{E}\bigl[W_n(\beta)^2\bigr] = \frac{1 - \pi_d}{1 - \pi_d \exp\bigl(\lambda(2\beta) - 2\lambda(\beta)\bigr)} < \infty
\qquad \Longleftrightarrow \qquad
\pi_d \exp\bigl(\lambda(2\beta) - 2\lambda(\beta)\bigr) < 1.
$$

3. (Weak disorder and positive $\beta_c$.) Whenever $\pi_d \exp(\lambda(2\beta) - 2\lambda(\beta)) < 1$ (which holds for all $0 \le \beta < \beta_{L^2}$ with $\beta_{L^2} > 0$, since $\lambda(2\beta) - 2\lambda(\beta) \to 0$ as $\beta \downarrow 0$ and $\pi_d < 1$), the martingale $(W_n(\beta))_{n \ge 0}$ converges in $L^2(\mathbb{P})$ to $W_\infty(\beta)$ with $\mathbb{E}[W_\infty(\beta)] = 1$, hence $\mathbb{P}(W_\infty(\beta) > 0) = 1$ (weak disorder) and $p(\beta) = \lambda(\beta)$.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): normalized partition function $W_n(\beta)$ and cumulant generating function $\lambda(\beta)$
- [Normalized partition-function martingale and zero–one dichotomy](normalized-partition-function-martingale.md): weak disorder criterion $\mathbb{P}(W_\infty(\beta) > 0) = 1$
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): equality of quenched and annealed free energy $p(\beta) = \lambda(\beta)$ in weak disorder

## Proof depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): Fubini expansion of $\mathbb{E}[W_n(\beta)^2]$ over two independent replica walks $S, S'$
- [Normalized partition-function martingale and zero–one dichotomy](normalized-partition-function-martingale.md): zero–one law upgrading $\mathbb{E}[W_\infty(\beta)] = 1$ to $W_\infty(\beta) > 0$ a.s.
- [The $L^p$ martingale convergence theorem](../../../Probability/martingales/martingale-convergence-theorems/tendsto-e-lp-norm-limit-process-of-e-lp.md): $L^2$ martingale convergence theorem for $L^2$-bounded martingales

## Sources

- E. Bolthausen, "A note on the diffusion of directed polymers in a random environment", *Communications in Mathematical Physics* 123 (1989), 529–534, Theorem and Lemma 2, [doi:10.1007/BF01218584](https://doi.org/10.1007/BF01218584).
- J. Z. Imbrie and T. Spencer, "Diffusion of directed polymers in a random environment", *Journal of Statistical Physics* 52 (1988), 609–626, [doi:10.1007/BF01019720](https://doi.org/10.1007/BF01019720).
- F. Comets, *Directed Polymers in Random Environments*, LNM 2175, Springer, 2017, Chapter 3, Theorem 3.3, [doi:10.1007/978-3-319-50487-2](https://doi.org/10.1007/978-3-319-50487-2).
