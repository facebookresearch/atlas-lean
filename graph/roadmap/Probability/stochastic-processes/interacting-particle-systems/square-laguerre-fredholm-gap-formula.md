# Fredholm expansion for the largest square Laguerre point

For every integer $j\ge 0$, let $\ell_j$ be the degree-$j$ polynomial with positive leading coefficient in the orthonormal polynomial sequence for the weight $e^{-x}\,dx$ on $[0,\infty)$. Thus $\int_0^\infty\ell_i(x)\ell_j(x)e^{-x}\,dx$ equals $1$ for $i=j$ and $0$ otherwise. For an integer $N\ge 1$ define the square Laguerre projection kernel on $[0,\infty)^2$ by

$$
K_N(x,y)=e^{-(x+y)/2}\sum_{j=0}^{N-1}\ell_j(x)\ell_j(y).
$$

Let $(X_1,\ldots,X_N)$ have the Laguerre density for $M=N$ on $[0,\infty)^N$ defined in the [finite Laguerre law](exponential-last-passage-laguerre-law.md). Then for every real $t\ge 0$,

$$
\mathbb P\!\left(\max_{1\le j\le N}X_j\le t\right)
=\sum_{k=0}^{N}\frac{(-1)^k}{k!}\int_{[t,\infty)^k}\det\!\bigl[K_N(x_i,x_j)\bigr]_{i,j=1}^k\,d^k x.
$$

Here $d^k x$ denotes product Lebesgue measure, and the $k=0$ term is $1$. Including the boundary $t$ in the integration domain does not change the integral. By the finite Laguerre law, the same formula gives $\mathbb P(H(N,N)\le t)$ for rate-one exponential weights.

## Depends on

- [The Laguerre law for exponential last-passage percolation](exponential-last-passage-laguerre-law.md) — the joint Laguerre density and the definition of $H$.

## Proof depends on

- [The Laguerre law for exponential last-passage percolation](exponential-last-passage-laguerre-law.md) — identifies the gap probability with the last-passage distribution.

## Proof outline

The determinant of the evaluation matrix $[\ell_{j-1}(x_i)e^{-x_i/2}]_{i,j=1}^N$ is a constant times the Vandermonde times $\prod_i e^{-x_i/2}$. Its square is $\det[K_N(x_i,x_j)]_{i,j=1}^N$, whose integral is $N!$ by orthonormality. For each $1\le k\le N$, integrating out $N-k$ coordinates in this determinant gives $(N-k)!$ times the corresponding $k$-point determinant, using the projection identity for $K_N$. Expanding the product of the $N$ indicators that the points do not exceed $t$ gives the stated coefficients. Every kernel matrix is a Gram matrix, so its determinant is nonnegative and at most the product of its diagonal entries; the diagonal is integrable with integral $N$.

## Sources

- Kurt Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. 209 (2000), 437–476, [published article](https://doi.org/10.1007/s002200050027), [arXiv version](https://arxiv.org/pdf/math/9903134): Proposition 1.4, (1.18), and the proof of Theorem 1.6, (1.23) and its Laguerre kernel formula, at $\alpha_N=0$; §3, (3.2)–(3.5), for the analogous discrete projection-kernel expansion.
