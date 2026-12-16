# Generic Gaussian tilt of a sphere measure

A countable mixture of independent pure-spin Gaussian processes defines a random exponential tilt of any probability measure on a Euclidean unit sphere.

Let $N\ge1$, let $S^{N-1}=\{z\in\mathbb R^N:\|z\|_2=1\}$, and let $\nu$ be a probability measure on $S^{N-1}$. For every integer $p\ge1$, let

$$
g_p(z)=\sum_{1\le i_1,\ldots,i_p\le N}g_{i_1,\ldots,i_p}z_{i_1}\cdots z_{i_p},
$$

where all coefficients are independent standard Gaussians, independently over $p$. Let $(x_p)_{p\ge1}$ be independent uniform random variables on $[0,1]$, independent of the Gaussian coefficients. For $v\ge1$, define

$$
g_v(z)=v\sum_{p\ge1}2^{-p}x_pg_p(z),
\qquad
d\nu_{g_v}(z)=\frac{e^{g_v(z)}\,d\nu(z)}{\int e^{g_v(w)}\,d\nu(w)}.
$$

Assume that the denominator is finite. Write $\langle\cdot\rangle$ for expectation over independent replicas $z^1,z^2,\ldots$ from $\nu_{g_v}$, and write $\mathbb E_g$ and $\mathbb E_x$ for expectation over the Gaussian coefficients and over $(x_p)$, respectively.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Panchenko, "A note on Talagrand's positivity principle", *Electronic Communications in Probability* 12 (2007), 401–410, equation (1), [doi:10.1214/ECP.v12-1326](https://doi.org/10.1214/ECP.v12-1326).
