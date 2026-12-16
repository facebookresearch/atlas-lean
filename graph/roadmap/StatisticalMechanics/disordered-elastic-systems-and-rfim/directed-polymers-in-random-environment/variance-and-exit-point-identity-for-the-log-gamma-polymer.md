# Variance and exit-point identity for the log-gamma polymer

With stationary boundary weights, the variance of the free energy $\log Z_{m,n}$ equals an explicit linear term plus twice the expected weighted length of the path's excursion along an axis.

Let $0 < \theta < \mu$ and take the [log-gamma polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md), with partition functions $Z_{m,n}$, quenched measures $Q^\omega_{m,n}$ on up-right paths $x = (x_k)$ from $(0,0)$ to $(m,n)$, and annealed expectation $E_{m,n}$ (the expectation over both the environment and the path). Let $\Psi_k(s) = \frac{d^{k+1}}{ds^{k+1}} \log \Gamma(s)$ be the polygamma functions, so $\Psi_0$ is the digamma and $\Psi_1$ the trigamma function. The exit points of a path from the two axes are

$$
\xi_x = \max\{k \ge 0 : x_i = (i, 0) \text{ for } 0 \le i \le k\}, \qquad \xi_y = \max\{k \ge 0 : x_j = (0, j) \text{ for } 0 \le j \le k\},
$$

and for $(m, n) \neq (0, 0)$ exactly one of them is $0$ on every path. For $\theta, x > 0$ put

$$
L(\theta, x) = \int_0^x \big(\Psi_0(\theta) - \log y\big)\, x^{-\theta}\, y^{\theta - 1}\, e^{x - y}\, dy .
$$

**Theorem (Seppäläinen, 2012).** For all $m, n \in \mathbb{Z}_+$,

$$
\operatorname{Var}(\log Z_{m,n}) = n\,\Psi_1(\mu - \theta) - m\,\Psi_1(\theta) + 2\, E_{m,n}\Big[\sum_{i=1}^{\xi_x} L\big(\theta, Y_{i,0}^{-1}\big)\Big]
$$

and

$$
\operatorname{Var}(\log Z_{m,n}) = -n\,\Psi_1(\mu - \theta) + m\,\Psi_1(\theta) + 2\, E_{m,n}\Big[\sum_{j=1}^{\xi_y} L\big(\mu - \theta, Y_{0,j}^{-1}\big)\Big],
$$

where an empty sum, for $\xi_x = 0$ or $\xi_y = 0$, is $0$.

The source notes that $L(\theta, x) > 0$, since $L(\theta, x) = -\Gamma(\theta)\, x^{-\theta} e^{x} \operatorname{Cov}[\log A, \mathbf{1}\{A \le x\}]$ for $A \sim \operatorname{Gamma}(\theta, 1)$, and that $\mathbb{E}\, L(\theta, A) = \Psi_1(\theta)$. The proof splits $\log Z_{m,n}$ along the four sides of the rectangle and uses the independence that the Burke property gives on its north and east sides.

## Depends on

- [Log-gamma directed polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md): the weights, partition functions and polymer measures

## Proof depends on

- [Burke property of the log-gamma polymer](burke-property-of-the-log-gamma-polymer.md): independence and laws of the partition-function ratios on the north and east sides of the rectangle

## Sources

- T. Seppäläinen, "Scaling for a one-dimensional directed polymer with boundary conditions", *The Annals of Probability* 40 (2012), 19–73, §3.3, (3.15)–(3.17) and Theorem 3.7; numbering as in the author's corrected version [arXiv:0911.2446v4](https://arxiv.org/abs/0911.2446v4), [doi:10.1214/10-AOP617](https://doi.org/10.1214/10-AOP617).
