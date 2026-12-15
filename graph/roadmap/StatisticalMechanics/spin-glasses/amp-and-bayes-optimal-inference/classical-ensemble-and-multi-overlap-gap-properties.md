# Classical, ensemble, and multi-overlap gap properties

Let $(\Sigma_N,\rho_N)$ be a metric space of solutions, let $\Xi$ be a family of problem instances, and let $L_N(\sigma,\xi)$ be the cost of $\sigma\in\Sigma_N$ for $\xi\in\Xi$. Write

$$
c_*(\xi)=\min_{\sigma\in\Sigma_N}L_N(\sigma,\xi).
$$

For $\mu>0$, a solution $\sigma$ is *$\mu$-optimal* for $\xi$ if

$$
L_N(\sigma,\xi)\le c_*(\xi)+\mu.
$$

Fix $0\le\nu_1<\nu_2$.

1. An instance $\xi$ has the *overlap gap property* with parameters $(\mu,\nu_1,\nu_2)$ if every two $\mu$-optimal solutions $\sigma,\tau$ satisfy $\rho_N(\sigma,\tau)\le\nu_1$ or $\rho_N(\sigma,\tau)\ge\nu_2$.

2. The family $\Xi$ has the *ensemble overlap gap property* with these parameters if the same alternative holds for every $\xi,\psi\in\Xi$, every $\mu$-optimal $\sigma$ for $\xi$, and every $\mu$-optimal $\tau$ for $\psi$. When $\xi$ and $\psi$ are probabilistically independent, the close alternative $\rho_N(\sigma,\tau)\le\nu_1$ is also excluded.

3. For an integer $m\ge2$, the family $\Xi$ has the *multi-overlap gap property* with parameters $(\mu,\nu_1,\nu_2,m)$ if, for every $\xi_1,\ldots,\xi_m\in\Xi$ and every choice of $\mu$-optimal solutions $\sigma_i$ for $\xi_i$, at least one pair $i<j$ satisfies $\rho_N(\sigma_i,\sigma_j)\le\nu_1$ or $\rho_N(\sigma_i,\sigma_j)\ge\nu_2$.

Thus the forbidden configuration for the multi-overlap gap property is an $m$-tuple whose every pairwise distance lies in $(\nu_1,\nu_2)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Gamarnik, "The overlap gap property: A topological barrier to optimizing over random structures", arXiv:2109.14409v1, "The OGP and its variants", pp. 9–11, [arXiv:2109.14409](https://arxiv.org/abs/2109.14409); published in *Proceedings of the National Academy of Sciences* 118 (2021), e2108492118, [doi:10.1073/pnas.2108492118](https://doi.org/10.1073/pnas.2108492118).
