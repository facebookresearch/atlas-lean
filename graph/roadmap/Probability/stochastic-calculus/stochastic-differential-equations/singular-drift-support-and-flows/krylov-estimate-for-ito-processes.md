# Krylov's estimate for Ito processes

For an Ito process with bounded drift and uniformly elliptic bounded volatility, the expected occupation of a bounded domain up to the first exit is controlled by the $L^d$ norm of the test function.

**Theorem (Krylov's estimate).** Let $X_t=x+\int_0^tb_s\,ds+\int_0^t\sigma_s\,dB_s$ be an Ito process in $\mathbb R^d$, where $B$ is a $d$-dimensional Brownian motion and $b,\sigma$ are progressively measurable with $|b_s|\le K$ and $\lambda|\xi|^2\le\xi^\top\sigma_s\sigma_s^\top\xi\le K|\xi|^2$ for all $s$ and $\xi\in\mathbb R^d$, for constants $0<\lambda\le K$. Let $D\subset\mathbb R^d$ be a bounded domain containing $x$ and $\tau_D=\inf\{t\ge0:X_t\notin D\}$. Then there is $N=N(d,\lambda,K,\operatorname{diam}D)$ such that for every Borel $f\ge0$ on $\mathbb R^d$,

$$\mathbb E\int_0^{\tau_D}f(X_s)\,ds\le N\,\|f\|_{L^d(D)} .$$

## Expansion

Reduce to smooth f with compact support in D by monotone class arguments. Construct, for each such f, a solution of a Bellman-type fully nonlinear elliptic inequality whose supremum is controlled by the L^d norm of f via the Aleksandrov-Bakelman-Pucci maximum principle. Apply Ito's formula to this function along X up to the exit time and use the ellipticity bounds to dominate the occupation integral.

## Depends on

- [Itô processes and their quadratic variation](../../it-s-formula/ito-processes-and-their-quadratic-variation.md)

## Proof depends on

- [Itô's formula for Itô processes with bounded coefficients](../../it-s-formula/ito-formula-for-ito-processes-with-bounded-coeff.md)

## Sources

- N. V. Krylov, Controlled Diffusion Processes, Springer (1980), Chapter 2, Section 2.2, <https://doi.org/10.1007/978-1-4612-6051-6>.
