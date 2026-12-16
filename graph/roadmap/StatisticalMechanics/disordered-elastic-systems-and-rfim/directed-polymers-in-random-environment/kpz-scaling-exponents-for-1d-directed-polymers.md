# KPZ fluctuation and wandering exponents for 1+1D directed polymers

For the solvable $1+1$-dimensional log-gamma directed polymer with stationary boundary weights, the free-energy variance scales as $n^{2/3}$ ($\chi = 1/3$) and the transversal path fluctuation scales as $n^{2/3}$ ($\xi = 2/3$), proving the KPZ scaling exponents and $\chi = 2\xi - 1$.

Consider upright nearest-neighbor lattice paths $\pi$ in $\mathbb{Z}_{\ge 0}^2$ (each step $(1, 0)$ or $(0, 1)$) in the *log-gamma random environment* of Seppäläinen (2012) with fixed bulk parameter $\gamma > 0$ and boundary parameter $\theta \in (0, \gamma)$. Let $\Psi_k(z) := \frac{d^{k+1}}{dz^{k+1}} \log \Gamma(z)$ denote the polygamma functions ($\Psi_0$ digamma, $\Psi_1$ trigamma), and define the characteristic direction $(m_n, n)$ with $m_n = \lfloor n \Psi_1(\gamma - \theta) / \Psi_1(\theta) \rfloor$.

- (*Boundary-free log-gamma polymer.*) Assign i.i.d. bulk weights $\omega_{i, j}$ with $\omega_{i, j}^{-1} \sim \operatorname{Gamma}(\gamma, 1)$ for $(i, j) \in \mathbb{Z}_{\ge 1}^2$, defining $Z_{m, n} := \sum_{\pi : (1, 1) \to (m, n)} \prod_{(i, j) \in \pi} \omega_{i, j}$ and quenched path measure $\mu_{m, n}^{\omega}(\pi) := Z_{m, n}^{-1} \prod_{(i, j) \in \pi} \omega_{i, j}$.
- (*Stationary log-gamma polymer.*) Assign independent weights with $\omega_{0, 0} := 1$, horizontal boundary weights $U_i := \omega_{i, 0}$ with $U_i^{-1} \sim \operatorname{Gamma}(\theta, 1)$ ($i \ge 1$), vertical boundary weights $V_j := \omega_{0, j}$ with $V_j^{-1} \sim \operatorname{Gamma}(\gamma - \theta, 1)$ ($j \ge 1$), and bulk weights $\omega_{i, j}^{-1} \sim \operatorname{Gamma}(\gamma, 1)$ ($i, j \ge 1$), defining the *stationary partition function* $Z_{m, n}^{\mathrm{stat}} := \sum_{\pi : (0, 0) \to (m, n)} \prod_{(i, j) \in \pi} \omega_{i, j}$ and quenched measure $\mu_{m, n}^{\mathrm{stat}}(\pi) := (Z_{m, n}^{\mathrm{stat}})^{-1} \prod_{(i, j) \in \pi} \omega_{i, j}$.

**Theorem (Seppäläinen, 2012, Theorems 2.1, 2.3, 2.4, and 2.5).** For every $\gamma > 0$ and $\theta \in (0, \gamma)$, there exist finite positive constants $0 < c_1 \le C_1 < \infty$ (depending on $\gamma$ and $\theta$) such that for all sufficiently large $n$:

1. (Free-energy fluctuation exponent $\chi = 1/3$.) For the stationary log-gamma polymer $Z_{m_n, n}^{\mathrm{stat}}$, the variance obeys two-sided $n^{2/3}$ bounds:

$$
c_1\, n^{2/3} \le \operatorname{Var}\bigl(\log Z_{m_n, n}^{\mathrm{stat}}\bigr) \le C_1\, n^{2/3},
$$

while for the boundary-free partition function $Z_{m_n, n}$ there are deterministic numbers $a_n$ with $\mathbb{P}\bigl(|\log Z_{m_n, n} - a_n| \ge b\, n^{1/3}\bigr) \le C_1 b^{-3/2}$ for all $b \ge 1$.

2. (Transversal wandering / roughness exponent $\xi = 2/3$.) Along the characteristic diagonal under the stationary quenched measure $\mu_{m_n, n}^{\mathrm{stat}}$, the polymer path $\pi$ deviates from the straight line connecting $(0, 0)$ to $(m_n, n)$ on exact order $n^{2/3}$: for every $\tau \in [0, 1)$ and $\delta > 0$ there exists $b > 0$ such that the averaged stationary quenched probability that some point of the path at height $\lfloor \tau n \rfloor$ lies farther than $b n^{2/3}$ horizontally from $\tau m_n$ is at most $\delta$, and conversely for sufficiently small $c > 0$ the averaged stationary quenched probability of staying within $c n^{2/3}$ is bounded away from $1$. For the boundary-free measure $\mu_{m_n, n}^{\omega}$, the matching $O(n^{2/3})$ upper transversal fluctuation bound holds.

For the log-gamma polymer, these exponents satisfy the $1+1$D KPZ scaling relation $\chi = 2\xi - 1$ ($\frac{1}{3} = 2 \cdot \frac{2}{3} - 1$).

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): directed polymer partition function and quenched path measure
- [Elastic manifold roughness and Flory scaling exponents](../elastic-interfaces-and-imry-ma/elastic-manifold-roughness-and-flory-exponents.md): roughness exponent $\zeta = \xi$ and free-energy fluctuation exponent $\theta = \chi$

## Proof depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): directed polymer partition-function framework (upright log-gamma recursion and Burke property are decomposed in the Expansion)

## Background

- [1:2:3 scaling invariance of the KPZ fixed point](../../../Probability/stochastic-processes/stochastic-heat-equation-and-kpz/kpz-fixed-point-scaling-invariance/kpz-fixed-point-123-scaling-invariance.md): continuum 1:2:3 scaling invariance of the KPZ fixed point
- [Wiener chaos series of the multiplicative SHE started from a point](../../../Probability/stochastic-processes/stochastic-heat-equation-and-kpz/she-chaos-series-from-a-point.md): continuum directed polymer partition function via the multiplicative SHE Wiener chaos series

## Expansion

Break into: (1) Burke property of the log-gamma recursion $Z_{i,j} = \omega_{i,j}(Z_{i-1,j} + Z_{i,j-1})$ — invariance of independent reciprocal-gamma edge-ratio increments $(Z_{i,j}/Z_{i-1,j}, Z_{i,j}/Z_{i,j-1})$ along down-right lattice paths; (2) exact variance identity expressing $\operatorname{Var}(\log Z_{m,n}^{\mathrm{stat}})$ via the expected exit-point length from the boundary; (3) coupling monotonicity (crossing lemma for upright paths) yielding two-sided $n^{2/3}$ variance and path-fluctuation bounds for the stationary model; (4) comparison inequalities transferring the $O(n^{2/3})$ upper bounds to the boundary-free log-gamma polymer.

## Sources

- T. Seppäläinen, "Scaling for a one-dimensional directed polymer with boundary conditions", *The Annals of Probability* 40 (2012), 19–73, Theorems 2.1, 2.3, 2.4, and 2.5, [doi:10.1214/10-AOP617](https://doi.org/10.1214/10-AOP617).
- F. Comets, *Directed Polymers in Random Environments*, LNM 2175, Springer, 2017, Chapter 10, §10.2–10.3, [doi:10.1007/978-3-319-50487-2](https://doi.org/10.1007/978-3-319-50487-2).
