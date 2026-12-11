# Strong disorder of directed polymers in dimensions d = 1 and d = 2

In spatial dimensions $d = 1$ and $d = 2$, recurrence of the two-replica difference walk forces very strong disorder at every strictly positive inverse temperature $\beta > 0$: $p(\beta) < \lambda(\beta)$ and $W_\infty(\beta) = 0$ almost surely.

Let $d \in \{1, 2\}$, and let $(\omega(i, x))_{i \ge 1,\, x \in \mathbb{Z}^d}$ be an i.i.d. non-degenerate environment with $\mathbb{E}[\omega(1, 0)] = 0$, $\operatorname{Var}(\omega(1, 0)) = 1$, and $\lambda(\beta) = \log \mathbb{E}[e^{\beta \omega(1, 0)}] < \infty$ for all $\beta \in \mathbb{R}$.

**Theorem (Carmona–Hu, 2002; Comets–Shiga–Yoshida, 2003; Lacoin, 2010; Berger–Lacoin, 2017).** For every $\beta > 0$:

1. (Strong disorder in $d = 1, 2$.) The normalized partition-function martingale vanishes almost surely:

$$
\lim_{n \to \infty} W_n(\beta) = 0 \qquad \mathbb{P}\text{-a.s.},
$$

so $\beta_c = 0$ in dimensions $d = 1$ and $d = 2$.

2. (Very strong disorder and high-temperature asymptotics in $d = 1, 2$.) The quenched free energy is strictly smaller than the annealed free energy at every positive inverse temperature ($p(\beta) < \lambda(\beta)$, so $\bar{\beta}_c = 0$). Quantitatively, for sufficiently small $\beta > 0$ (Lacoin, 2010, Theorems 1.3–1.5):
   - in $d = 1$, $c \beta^4 \le \lambda(\beta) - p(\beta) \le c^{-1} \beta^4 [1 + (\log \beta)^2]$ for general finite-exponential-moment environments, and $c \beta^4 \le \lambda(\beta) - p(\beta) \le c^{-1} \beta^4$ without the logarithmic factor for Gaussian environments;
   - in $d = 2$, Lacoin (2010, Theorem 1.5) proves $\exp(-c / \beta^4) \le \lambda(\beta) - p(\beta) \le \exp(-1 / (c \beta^2))$ (showing non-analyticity at $\beta = 0$), and Berger–Lacoin (2017, Theorem 2.1) sharpen the exact rate to

$$
\lim_{\beta \downarrow 0} \beta^2 \log\bigl(\lambda(\beta) - p(\beta)\bigr) = -\pi.
$$

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): lattice directed polymer partition function $Z_n(\beta)$ and $W_n(\beta)$
- [Normalized partition-function martingale and zero–one dichotomy](normalized-partition-function-martingale.md): strong disorder definition $W_\infty(\beta) = 0$ a.s.
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): quenched free energy $p(\beta)$ and very strong disorder $p(\beta) < \lambda(\beta)$

## Proof depends on

- [Comets–Shiga–Yoshida replica-overlap localization theorem](comets-shiga-yoshida-localization-characterization.md): equivalence of strong disorder with divergence of the overlap series $\sum I_n$
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): superadditivity and coarse-graining of $W_n(\beta)$ across spatial blocks

## Expansion

Break into: (1) fractional-moment upper bound $\mathbb{E}[W_n(\beta)^\theta]$ via change of measure (tilting the environment along a single polymer corridor or coarse-grained block); (2) coarse-graining percolation reduction showing that $\mathbb{E}[W_m(\beta)^\theta] < \varepsilon_d$ at a single finite scale $m$ implies $p(\beta) < \lambda(\beta)$; (3) $d = 1$ Gaussian/tilting estimate at scale $m \asymp \beta^{-4}$ giving $\lambda(\beta) - p(\beta) \asymp \beta^4$; (4) $d = 2$ multi-scale tilting at scale $m \asymp \exp(c \beta^{-4})$ (Lacoin 2010) and Berger–Lacoin (2017) renormalization yielding $-\pi / \beta^2$.

## Sources

- P. Carmona and Y. Hu, "On the partition function of a directed polymer in a Gaussian random environment", *Probability Theory and Related Fields* 124 (2002), 431–457, Theorem 1.1, [doi:10.1007/s004400200213](https://doi.org/10.1007/s004400200213).
- F. Comets, T. Shiga, and N. Yoshida, "Directed polymers in a random environment: path localization and strong disorder", *Bernoulli* 9 (2003), 705–723, Theorem 2.3, [doi:10.3150/bj/1066223275](https://doi.org/10.3150/bj/1066223275).
- H. Lacoin, "New bounds for the free energy of directed polymers in dimension $1 + 1$ and $1 + 2$", *Communications in Mathematical Physics* 294 (2010), 471–503, Theorems 1.3–1.5, [doi:10.1007/s00220-009-0957-3](https://doi.org/10.1007/s00220-009-0957-3).
- Q. Berger and H. Lacoin, "The high-temperature behavior for the directed polymer in dimension $1 + 2$", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 53 (2017), 430–450, Theorem 2.1, [doi:10.1214/15-AIHP721](https://doi.org/10.1214/15-AIHP721).
- F. Comets, *Directed Polymers in Random Environments*, LNM 2175, Springer, 2017, Chapter 6, Theorem 6.1, [doi:10.1007/978-3-319-50487-2](https://doi.org/10.1007/978-3-319-50487-2).
