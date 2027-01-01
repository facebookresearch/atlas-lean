# Entire Laplace transform of the Dickman function

Let $\rho$ be a Dickman–de Bruijn function, and let $\gamma=\lim_{n\to\infty}(\sum_{k=1}^{n}1/k-\log n)$, with $\log$ denoting the natural logarithm. The one-sided Laplace integral is absolutely convergent for every $s\in\mathbb C$ and defines an entire function given by

$$
\widehat{\rho}(s)=\int_0^\infty \rho(u)e^{-su}\,du=\exp\!\left(\gamma+\int_0^s\frac{e^{-t}-1}{t}\,dt\right).
$$

The complex integral is taken along the straight segment from $0$ to $s$, with the integrand assigned its limiting value $-1$ at $t=0$.

## Depends on

- [Dickman–de Bruijn functions](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/is-dickman-de-bruijn.md)
- [The one-sided Laplace transform](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace.md)
- [Convergence of the Laplace transform](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-convergent.md)

## Proof depends on

- [Unit-interval integral identity for the Dickman function](dickman-integral-equation.md)
- [Gamma-function upper bound for the Dickman function](dickman-gamma-bound.md)
- [Nonnegativity of the Dickman–de Bruijn function](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/nonneg-of-nonneg.md)
- [The Dickman–de Bruijn function vanishes on the negative reals](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/eq-zero-of-neg.md)
- [The Dickman–de Bruijn function equals one on the unit interval](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/eq-one-of-mem-icc.md)

## Sources

- A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*, J. Théor. Nombres Bordeaux 5 (1993), no. 2, 411–484, doi:10.5802/jtnb.101, Section 2, equations (2.3) and (2.15), and Lemma 2.6, equation (2.16), pp. 422, 426–427.
