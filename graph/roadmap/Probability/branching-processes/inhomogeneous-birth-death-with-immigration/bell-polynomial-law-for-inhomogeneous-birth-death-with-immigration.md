# Bell-polynomial transition law for time-inhomogeneous linear birth–death processes with immigration

Let $t_0 \in \mathbb{R}$ and let $\lambda, \mu, \nu : [t_0, \infty) \to (0, \infty)$ be positive, bounded, continuous intensity functions representing per-capita birth, per-capita death, and immigration rates, respectively. Let $\{N(t),\, t \ge t_0\}$ be the time-inhomogeneous linear birth–death process with immigration on $\mathbb{N}_0$ whose transitions are $n \to n + 1$ at rate $n\lambda(t) + \nu(t)$ ($n \in \mathbb{N}_0$) and $n \to n - 1$ at rate $n\mu(t)$ ($n \in \mathbb{N}$). Its transition probabilities $p_{j,n}(t \mid t_0) = \mathbb{P}\{N(t) = n \mid N(t_0) = j\}$ ($j, n \in \mathbb{N}_0$, $t \ge t_0$) satisfy the Kolmogorov forward equations

$$\frac{d}{dt} p_{j,0}(t \mid t_0) = -\nu(t)\,p_{j,0}(t \mid t_0) + \mu(t)\,p_{j,1}(t \mid t_0),$$

$$\frac{d}{dt} p_{j,n}(t \mid t_0) = \bigl[(n - 1)\lambda(t) + \nu(t)\bigr] p_{j,n-1}(t \mid t_0) - \bigl[n(\lambda(t) + \mu(t)) + \nu(t)\bigr] p_{j,n}(t \mid t_0) + (n + 1)\mu(t)\,p_{j,n+1}(t \mid t_0)$$

for $n \ge 1$, with initial condition $\lim_{t \downarrow t_0} p_{j,n}(t \mid t_0) = \delta_{j,n}$. Define for $t \ge s \ge t_0$ the cumulative intensities

$$\Lambda(t \mid s) = \int_s^t \lambda(\tau)\,d\tau, \qquad M(t \mid s) = \int_s^t \mu(\tau)\,d\tau, \qquad A(t \mid t_0) = \int_{t_0}^t \lambda(\tau)\,e^{M(\tau \mid t_0) - \Lambda(\tau \mid t_0)}\,d\tau.$$

**Theorem.** For all $t \ge t_0$ and $j, n \in \mathbb{N}_0$:

1. *(Probability generating function.)* For $z \in [0, 1]$, the probability generating function $G_j(z, t) = \sum_{n=0}^{\infty} z^n p_{j,n}(t \mid t_0)$ factorizes as $G_j(z, t) = G_0(z, t)\,H_j(z, t)$, where

$$G_0(z, t) = \exp\!\left((z - 1)\int_{t_0}^t \frac{\nu(u)\,e^{\Lambda(t \mid u) - M(t \mid u)}}{1 - (z - 1)e^{\Lambda(t \mid t_0) - M(t \mid t_0)}\bigl[A(t \mid t_0) - A(u \mid t_0)\bigr]}\,du\right)$$

and $H_j(z, t)$ ($H_0 \equiv 1$) is the probability generating function of the corresponding time-inhomogeneous linear birth–death process without immigration started from $j$ individuals at $t_0$:

$$H_j(z, t) = \left(\frac{1 + (z - 1)e^{\Lambda(t \mid t_0) - M(t \mid t_0)}\bigl[1 - A(t \mid t_0)\bigr]}{1 - (z - 1)e^{\Lambda(t \mid t_0) - M(t \mid t_0)} A(t \mid t_0)}\right)^j.$$

2. *(Bell-polynomial transition law from zero.)* Starting from $j = 0$, for every $n \in \mathbb{N}_0$,

$$p_{0,n}(t \mid t_0) = \exp\!\left(-\int_{t_0}^t \frac{\nu(u)\,e^{\Lambda(t \mid u) - M(t \mid u)}}{1 + e^{\Lambda(t \mid t_0) - M(t \mid t_0)}\bigl[A(t \mid t_0) - A(u \mid t_0)\bigr]}\,du\right) \frac{B_n(d_1, \dots, d_n)}{n!},$$

where $B_n$ are the complete Bell polynomials ($B_0 = 1$ and $B_{m+1}(d_1, \dots, d_{m+1}) = \sum_{i=0}^{m} \binom{m}{i} B_{m-i}(d_1, \dots, d_{m-i})\,d_{i+1}$) and, for $r \ge 1$,

$$d_r(t \mid t_0) = r!\,e^{(r - 1)[\Lambda(t \mid t_0) - M(t \mid t_0)]} \int_{t_0}^t \frac{\nu(u)\,e^{\Lambda(t \mid u) - M(t \mid u)}\bigl[A(t \mid t_0) - A(u \mid t_0)\bigr]^{r - 1}}{\bigl(1 + e^{\Lambda(t \mid t_0) - M(t \mid t_0)}\bigl[A(t \mid t_0) - A(u \mid t_0)\bigr]\bigr)^{r + 1}}\,du.$$

In particular, at $t = t_0$ one has $d_r(t_0 \mid t_0) = 0$ for all $r \ge 1$, recovering $p_{0,n}(t_0 \mid t_0) = \delta_{0,n}$; for $j \ge 1$, $p_{j,n}(t \mid t_0)$ is the discrete convolution of $p_{0,\cdot}(t \mid t_0)$ with the zero-immigration transition probabilities of $H_j$.

## Depends on

- [Complete Bell polynomials](../../../Analysis/special-functions/elementary-transcendental-functions/exponential-autonomous-functions/complete-bell-polynomial.md)
- [Is Forward Solution](../linear-birth-death-process/is-forward-solution.md)
- [Prob](../linear-birth-death-process/prob-2.md)

## Expansion

1. Convert the forward Kolmogorov system (1) into the first-order linear PDE for the probability generating function $G_j(z, t)$ with $G_j(z, t_0) = z^j$, and solve it by the method of characteristics to obtain Proposition 1, Eq. (5) and the factorization $G_j = G_0 H_j$ (Eqs. (8)–(9)).
2. Write $G_0(z, t) = p_{0,0}(t \mid t_0)\,\exp\bigl(\sum_{r=1}^{\infty} d_r(t \mid t_0)\,z^r / r!\bigr)$ by expanding the integrand of $\log G_0(z, t)$ as a geometric series in $z$ around $z = 0$ (justified on $[0, 1]$ since $A(t \mid t_0) \ge A(u \mid t_0)$ for $u \in [t_0, t]$).
3. Apply Faà di Bruno's formula / the exponential generating function of the complete Bell polynomials to extract the coefficient of $z^n$ in $G_0(z, t)$, proving Proposition 2, Eqs. (12)–(14).
4. Deduce the general initial-state law $p_{j,n}(t \mid t_0)$ by convolving $p_{0,\cdot}(t \mid t_0)$ with Kendall's zero-immigration transition probabilities $f_{j,n}(t \mid t_0)$.

## Sources

- V. Giorno and A. G. Nobile, "Bell Polynomial Approach for Time-Inhomogeneous Linear Birth–Death Process with Immigration", *Mathematics* 8(7) (2020), 1123, <https://doi.org/10.3390/math8071123>, Section 2, Eqs. (1)–(6), (8)–(11), Proposition 1, and Section 2.1, Proposition 2, Eqs. (12)–(14).
