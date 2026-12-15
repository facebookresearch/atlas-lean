# The ensemble overlap gap property obstructs stable algorithms

Assume that $(\Sigma_N,\rho_N)$, $L_N$, and a family $\Xi$ have the ensemble overlap gap property with parameters $(\mu,\nu_1,\nu_2)$. Let

$$
\xi_0,\xi_1,\ldots,\xi_T\in\Xi
$$

be an interpolation of instances. Suppose every $\mu$-optimal solution of $\xi_0$ is at distance at least $\nu_2$ from every $\mu$-optimal solution of $\xi_T$.

An algorithm $\mathcal A:\Xi\to\Sigma_N$ is *$\kappa$-stable* along this interpolation if

$$
\rho_N\bigl(\mathcal A(\xi_t),\mathcal A(\xi_{t+1})\bigr)\le\kappa
\qquad(0\le t<T).
$$

If

$$
\kappa<\nu_2-\nu_1,
$$

then a $\kappa$-stable algorithm cannot return a $\mu$-optimal solution at every $\xi_t$.

## Depends on

- [Classical, ensemble, and multi-overlap gap properties](classical-ensemble-and-multi-overlap-gap-properties.md): the ensemble gap alternative used along the interpolation

## Proof depends on

None.

## Sources

- D. Gamarnik, "The overlap gap property: A topological barrier to optimizing over random structures", arXiv:2109.14409v1, "OGP is an obstruction to stability", pp. 11–13, [arXiv:2109.14409](https://arxiv.org/abs/2109.14409); published in *Proceedings of the National Academy of Sciences* 118 (2021), e2108492118, [doi:10.1073/pnas.2108492118](https://doi.org/10.1073/pnas.2108492118).
