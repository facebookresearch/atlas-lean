# Exit-point bounds for the stationary log-gamma polymer

Along the characteristic direction, the distance $\xi_x$ that the polymer path with stationary boundary weights travels along an axis before entering the bulk is at most of order $N^{2/3}$. Its positive values are not of smaller order.

Let $0 < \theta < \mu$ and take the [log-gamma polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md), with quenched polymer measures $Q^\omega_{m,n}$ on the up-right paths $x = (x_k)$ from $(0,0)$ to $(m,n)$, environment law $\mathbb{P}$, and annealed measure $P = P_{m,n} = \mathbb{E}\, Q^\omega_{m,n}$. Let $\Psi_1$ be the trigamma function. The exit points of a path from the axes are

$$
\xi_x = \max\{k \ge 0 : x_i = (i, 0) \text{ for } 0 \le i \le k\}, \qquad \xi_y = \max\{k \ge 0 : x_j = (0, j) \text{ for } 0 \le j \le k\}.
$$

For a real scaling parameter $N \ge 1$, let $(m, n) \in \mathbb{N}^2$ satisfy

$$
|m - N \Psi_1(\mu - \theta)| \le \kappa_N \qquad\text{and}\qquad |n - N \Psi_1(\theta)| \le \kappa_N ,
$$

where $(\kappa_N)$ is a sequence with $\kappa_N \le C' N^{2/3}$ for a fixed constant $C' < \infty$.

**Theorem (Seppäläinen, 2012).**

1. (Quenched tails.) There are finite positive constants $\delta$, $\delta_1$, $c$, $c_1$ and $C$ such that for $N \ge 1$ and $1 \vee c\kappa_N \le u \le \delta N$,

    $$
    \mathbb{P}\Big[ Q^\omega_{m,n}\{\xi_x \ge u\} \ge e^{-\delta u^2/N} \Big] \;\le\; C \Big( \frac{N^{8/3}}{u^4} + \frac{N^2}{u^3} \Big),
    $$

    while for $N \ge 1$ and $u \ge 1 \vee c\kappa_N \vee \delta N$,

    $$
    \mathbb{P}\Big[ Q^\omega_{m,n}\{\xi_x \ge u\} \ge e^{-\delta_1 u} \Big] \;\le\; e^{-c_1 u} .
    $$

2. (Annealed tails.) There are constants $0 < \delta, c, c_1, C < \infty$ such that for $N \ge 1$, $P\{\xi_x \ge u\} \le C\big(N^{8/3}/u^4 + N^2/u^3\big)$ when $1 \vee c\kappa_N \le u \le \delta N$, and $P\{\xi_x \ge u\} \le 2e^{-c_1 u}$ when $u \ge 1 \vee c\kappa_N \vee \delta N$.
3. (No short exits.) If $\kappa_N = \gamma N^{2/3}$ for a constant $\gamma > 0$, then

    $$
    \lim_{\delta \searrow 0}\, \limsup_{N \to \infty}\, P\{1 \le \xi_x \le \delta N^{2/3}\} = 0 .
    $$

The same statements hold for $\xi_y$. In parts 1 and 2, the constants can be taken the same for all $0 < \theta < \mu$ in a compact set. The published article's proof of part 3 applies a reversal of the rectangle in a rectangle that varies. The author's corrected version (arXiv:0911.2446v4, Introduction and Lemma 5.4) and the erratum (Lemma 1, p. 2056) replace that step with a coupling of the polymer paths: for each fixed $\omega$, $Q^\omega_{m_1,n}(\xi_x > 0) \le Q^\omega_{m_2,n}(\xi_x > 0)$ whenever $0 < m_1 < m_2$ and $n \ge 0$.

## Depends on

- [Log-gamma directed polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md): the weights and the polymer measures

## Proof depends on

- [Burke property of the log-gamma polymer](burke-property-of-the-log-gamma-polymer.md): independence and laws of the partition-function ratios
- [Variance and exit-point identity for the log-gamma polymer](variance-and-exit-point-identity-for-the-log-gamma-polymer.md): relates the variance of $\log Z_{m,n}$ to the exit point

## Sources

- T. Seppäläinen, "Scaling for a one-dimensional directed polymer with boundary conditions", *The Annals of Probability* 40 (2012), 19–73, §4, (4.9), Lemma 4.3 and Corollary 4.4, and §5, Proposition 5.3; numbering as in the author's corrected version [arXiv:0911.2446v4](https://arxiv.org/abs/0911.2446v4), [doi:10.1214/10-AOP617](https://doi.org/10.1214/10-AOP617).
- T. Seppäläinen, "Erratum to 'Scaling for a one-dimensional directed polymer with boundary conditions'", *The Annals of Probability* 45 (2017), 2056–2058, Lemma 1 (p. 2056), [doi:10.1214/16-AOP1096](https://doi.org/10.1214/16-AOP1096).
