# Burke property of the log-gamma polymer

With the stationary boundary weights, the ratios of neighbouring partition functions along any down-right lattice path are independent, with the same reciprocal-gamma laws as the boundary weights.

Let $0 < \theta < \mu$ and take the [log-gamma polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md): independent weights with $U_{i,0}^{-1} \sim \operatorname{Gamma}(\theta, 1)$, $V_{0,j}^{-1} \sim \operatorname{Gamma}(\mu - \theta, 1)$ and $Y_{i,j}^{-1} \sim \operatorname{Gamma}(\mu, 1)$ for $i, j \in \mathbb{N}$, and partition functions $Z_{m,n}$, with $Z_{0,0} = 1$. For $(m, n) \in \mathbb{Z}_+^2 \setminus \{(0,0)\}$ put

$$
U_{m,n} = \frac{Z_{m,n}}{Z_{m-1,n}} \quad (m \ge 1), \qquad V_{m,n} = \frac{Z_{m,n}}{Z_{m,n-1}} \quad (n \ge 1),
$$

which agree with the boundary weights on the axes, and for $(i, j) \in \mathbb{N}^2$ put $X_{i-1,j-1} = \big(U_{i,j-1}^{-1} + V_{i-1,j}^{-1}\big)^{-1}$.

A down-right path is a sequence $z = (z_k)_{k \in \mathbb{Z}}$ in $\mathbb{Z}_+^2$ with each step $z_k - z_{k-1}$ equal to $(1, 0)$ or $(0, -1)$. Its edge $f_k = \{z_{k-1}, z_k\}$ carries $T_{f_k} = U_{z_k}$ if $f_k$ is horizontal and $T_{f_k} = V_{z_{k-1}}$ if $f_k$ is vertical. Its interior is the set $I$ of points $(i, j) \in \mathbb{Z}_+^2$ such that $(i + m, j + m)$ lies on the path for some $m \in \mathbb{N}$.

**Theorem (Seppäläinen, 2012).** For every down-right path $z$ in $\mathbb{Z}_+^2$, the random variables $\{T_{f_k}, X_x : k \in \mathbb{Z}, x \in I\}$ are mutually independent. Each $T_{f_k}$ on a horizontal edge has $T_{f_k}^{-1} \sim \operatorname{Gamma}(\theta, 1)$, each one on a vertical edge has $T_{f_k}^{-1} \sim \operatorname{Gamma}(\mu - \theta, 1)$, and each $X_x$ has $X_x^{-1} \sim \operatorname{Gamma}(\mu, 1)$.

In particular each ratio $U_{m,n}$ and $V_{m,n}$ has the same law as the boundary weights $U_{i,0}$ and $V_{0,j}$. The proof flips one corner of the path at a time, using the source's Lemma 3.2: for independent positive $U, V, Y$, the triple $\big(Y(1 + U/V),\, Y(1 + V/U),\, (U^{-1} + V^{-1})^{-1}\big)$ has the same law as $(U, V, Y)$ if and only if $U^{-1} \sim \operatorname{Gamma}(\theta, r)$, $V^{-1} \sim \operatorname{Gamma}(\mu - \theta, r)$ and $Y^{-1} \sim \operatorname{Gamma}(\mu, r)$ for some $0 < \theta < \mu$ and $r > 0$. The source calls this a Burke property, after Burke's theorem for queues.

## Depends on

- [Log-gamma directed polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md): the weights and the partition functions $Z_{m,n}$

## Proof depends on

None.

## Sources

- T. Seppäläinen, "Scaling for a one-dimensional directed polymer with boundary conditions", *The Annals of Probability* 40 (2012), 19–73, §3.1, Lemma 3.2 and Theorem 3.3, with (3.2) and (3.4); numbering as in the author's corrected version [arXiv:0911.2446v4](https://arxiv.org/abs/0911.2446v4), [doi:10.1214/10-AOP617](https://doi.org/10.1214/10-AOP617).
