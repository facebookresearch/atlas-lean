# Quenched free energy of directed polymers and annealed bound

By superadditivity of point-to-point partition functions and concentration of measure, the quenched free energy $p(\beta) = \lim_{n \to \infty} n^{-1} \log Z_n(\beta)$ exists almost surely and in $L^1$, is deterministic, and satisfies $p(\beta) \le \lambda(\beta)$.

Let $d \ge 1$ and $\beta \ge 0$, and let $(\omega(i, x))_{i \ge 1,\, x \in \mathbb{Z}^d}$ be an i.i.d. environment with $\lambda(\beta) = \log \mathbb{E}[e^{\beta \omega(1, 0)}] < \infty$ for all $\beta \in \mathbb{R}$.

**Theorem (Existence, self-averaging, and annealed bound for DPRE free energy).**

1. (Existence and determinism.) The limit

$$
p(\beta) := \lim_{n \to \infty} \frac{1}{n} \log Z_n(\beta) = \lim_{n \to \infty} \frac{1}{n} \mathbb{E}\bigl[\log Z_n(\beta)\bigr]
$$

exists $\mathbb{P}$-almost surely and in $L^1(\mathbb{P})$, is deterministic and finite, and is a convex, continuous function of $\beta \ge 0$ (and nondecreasing on $[0, \infty)$ whenever $\mathbb{E}[\omega(1, 0)] \ge 0$).

2. (Annealed upper bound.) By Jensen's inequality applied to $\log$, for every $n \ge 1$ and $\beta \ge 0$,

$$
\frac{1}{n} \mathbb{E}\bigl[\log Z_n(\beta)\bigr] \le \frac{1}{n} \log \mathbb{E}\bigl[Z_n(\beta)\bigr] = \lambda(\beta),
\qquad
\text{hence}
\qquad
p(\beta) \le \lambda(\beta).
$$

3. (Very strong disorder implies strong disorder.) Equivalently, $\lim_{n \to \infty} \frac{1}{n} \log W_n(\beta) = p(\beta) - \lambda(\beta) \le 0$ a.s. Whenever *very strong disorder* holds, meaning $p(\beta) < \lambda(\beta)$, the normalized martingale decays exponentially fast: $W_n(\beta) = \exp\bigl(-n(\lambda(\beta) - p(\beta)) + o(n)\bigr) \to 0$ almost surely. Conversely, weak disorder ($W_\infty(\beta) > 0$ a.s.) implies $p(\beta) = \lambda(\beta)$.

4. (Monotonicity in $\beta$.) The free-energy deficit $\beta \mapsto \lambda(\beta) - p(\beta)$ is nondecreasing on $[0, \infty)$, so there exists a critical threshold $\bar{\beta}_c \in [\beta_c, \infty]$ such that $p(\beta) = \lambda(\beta)$ for $0 \le \beta \le \bar{\beta}_c$ and $p(\beta) < \lambda(\beta)$ for $\beta > \bar{\beta}_c$.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): partition function $Z_n(\beta)$ and normalized martingale $W_n(\beta)$
- [Normalized partition-function martingale and zero–one dichotomy](normalized-partition-function-martingale.md): weak vs strong disorder via the limit $W_\infty(\beta)$

## Proof depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): supermultiplicative inequality $Z_{m+n}(\beta; x+y) \ge Z_m(\beta; x) \cdot Z_n(\beta; y) \circ \theta_{m,x}$
- [Kingman's subadditive ergodic theorem](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/kingman-s-subadditive-ergodic-theorem/kingman-ae-general.md): Kingman's subadditive ergodic theorem applied to $-\log Z_n(\beta)$
- [McDiarmid's bounded-differences inequality, finite i.i.d. case](../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/mcdiarmid-one-sided-finite-iid.md): bounded-differences / martingale concentration of $\log Z_n(\beta)$ around its mean

## Sources

- F. Comets, T. Shiga, and N. Yoshida, "Directed polymers in a random environment: path localization and strong disorder", *Bernoulli* 9 (2003), 705–723, Proposition 2.5, [doi:10.3150/bj/1066223275](https://doi.org/10.3150/bj/1066223275).
- F. Comets, *Directed Polymers in Random Environments*, LNM 2175, Springer, 2017, Theorem 2.1 and Proposition 3.2, [doi:10.1007/978-3-319-50487-2](https://doi.org/10.1007/978-3-319-50487-2).
