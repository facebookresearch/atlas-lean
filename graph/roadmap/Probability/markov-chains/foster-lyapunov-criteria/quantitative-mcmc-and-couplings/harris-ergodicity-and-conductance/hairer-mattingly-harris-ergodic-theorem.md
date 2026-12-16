# Hairer–Mattingly weighted total-variation contraction theorem

Under one-step geometric drift $PV \le \gamma V + K$ and one-step minorization on a sufficiently large sublevel set $\{V \le R\}$, a Markov kernel $P$ is a strict contraction in an explicit weighted total-variation metric without invoking split-chain renewal theory.

Let $P$ be a Markov transition kernel on a measurable space $(\mathcal{X}, \mathcal{B})$, and suppose:

1. (Geometric drift) There exist a measurable function $V : \mathcal{X} \to [0, \infty)$ and constants $\gamma \in [0, 1)$ and $K \ge 0$ such that $PV(x) \le \gamma V(x) + K$ for all $x \in \mathcal{X}$.
2. (Sublevel minorization) There exist $R > 2K / (1 - \gamma)$, $\alpha \in (0, 1)$, and a probability measure $\nu$ on $(\mathcal{X}, \mathcal{B})$ such that

$$
P(x, A) \ge \alpha \, \nu(A) \qquad \text{for all } x \in \{y \in \mathcal{X} : V(y) \le R\} \text{ and all } A \in \mathcal{B}.
$$

Define for $\beta > 0$ the weighted total-variation distance on probability measures with $\int V \, d\mu < \infty$ by

$$
\rho_\beta(\mu_1, \mu_2) := \int_{\mathcal{X}} (1 + \beta V(x)) \, |\mu_1 - \mu_2|(dx) = \sup_{|\varphi| \le 1 + \beta V} \left|\int \varphi \, d(\mu_1 - \mu_2)\right|.
$$

Then for any $\alpha_0 \in (0, \alpha)$ and $\gamma_0 \in (\gamma + 2K/R, 1)$, setting $\beta = \alpha_0 / K$ (when $K > 0$, or any $\beta > 0$ when $K = 0$) and $\bar\alpha = \max\{1 - (\alpha - \alpha_0), (2 + R \beta \gamma_0)/(2 + R \beta)\} < 1$, the kernel contracts $\rho_\beta$ in one step:

$$
\rho_\beta(\mu_1 P, \mu_2 P) \le \bar\alpha \, \rho_\beta(\mu_1, \mu_2).
$$

Consequently, $P$ admits a unique invariant probability measure $\pi$ with $\pi(V) < \infty$ and satisfies $\rho_\beta(\mu P^n, \pi) \le \bar\alpha^n \rho_\beta(\mu, \pi)$ for every probability measure $\mu$ with $\mu(V) < \infty$ and all $n \ge 0$.

## Proof sketch

Consider the dual seminorm $\|\varphi\|_\beta = \sup_{x \ne y} |\varphi(x) - \varphi(y)| / (2 + \beta V(x) + \beta V(y))$. Split pairs $(x, y)$ into the small-set case $V(x) + V(y) \le R$ (where the minorization overlap reduces the oscillation by a factor $1 - \alpha$) and the drift case $V(x) + V(y) > R$ (where $PV(x) + PV(y) \le \gamma(V(x) + V(y)) + 2K \le \gamma_0(V(x) + V(y))$). Balancing the two cases yields $\|P\varphi\|_\beta \le \bar\alpha \|\varphi\|_\beta$, and Banach's contraction principle on the complete metric space of finite-$V$-moment measures yields the unique invariant measure $\pi$.

## Depends on

- [Small sets and minorization conditions](small-sets-and-minorization-condition.md)
- [Geometric Foster–Lyapunov drift condition](foster-lyapunov-geometric-drift-condition.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Small sets and minorization conditions](small-sets-and-minorization-condition.md)
- [Geometric Foster–Lyapunov drift condition](foster-lyapunov-geometric-drift-condition.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Doeblin's argument](../../../mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tv-dist-pow-le-of-minorization.md)

## Sources

- M. Hairer and J. C. Mattingly, *Yet another look at Harris' ergodic theorem for Markov chains*, in Seminar on Stochastic Analysis, Random Fields and Applications VI, Progress in Probability 63, Birkhäuser (2011), 109–117, Theorems 1.3 and 3.1, [DOI:10.1007/978-3-0348-0021-1_7](https://doi.org/10.1007/978-3-0348-0021-1_7).
