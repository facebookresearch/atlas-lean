# Finite Laguerre Fredholm formula in edge coordinates

Fix $\gamma\ge1$, and let $a_N$ and $d_N$ be real sequences with $a_N=O(N^{1/3})$ and $d_N-(1+\gamma^{-1/2})a_N=o(N^{1/3})$. Put $M_N=\gamma N+a_N$, $c=(1+\sqrt\gamma)^2$, $\rho=\gamma^{-1/6}(1+\sqrt\gamma)^{4/3}$, $q_N=\rho N^{1/3}$, and $x_N(\xi)=cN+d_N+q_N\xi$. Consider a positive integer $N$ with $M_N$ an integer at least $N$, and put $\alpha_N=M_N-N$.

For a nonnegative integer $\alpha$, write $w_\alpha(x)=x^\alpha e^{-x}$ on $[0,\infty)$, with $x^0=1$ also at $x=0$. Let $\ell_j^\alpha(x)=\kappa_j x^j+\cdots$, $\kappa_j>0$, be the real Laguerre polynomials of degree $j$, normalized by

$$
\int_0^\infty\ell_i^\alpha(x)\ell_j^\alpha(x)w_\alpha(x)\,dx=\delta_{ij},
$$

where $\delta_{ij}$ is one if $i=j$ and zero otherwise. The Laguerre kernel, with the quotient at $x=y$ defined by continuity, is

$$
K_N^\alpha(x,y)=\frac{\kappa_{N-1}}{\kappa_N}
\frac{\ell_N^\alpha(x)\ell_{N-1}^\alpha(y)-\ell_N^\alpha(y)\ell_{N-1}^\alpha(x)}{x-y}
\sqrt{w_\alpha(x)w_\alpha(y)}.
$$

For every real $s$ with $x_N(s)\ge0$, the finite last-passage CDF is

$$
\mathbb P[H(M_N,N)\le x_N(s)]
=\sum_{k=0}^N\frac{(-1)^k}{k!}\int_{[s,\infty)^k}
\det\!\bigl[q_N K_N^{\alpha_N}(x_N(\xi_i),x_N(\xi_j))\bigr]_{i,j=1}^k\,d^k\xi.
$$

Integration is with respect to the product of $k$ copies of Lebesgue measure on the real line. The $k=0$ term is $1$. This is the finite formula, not a limit of the kernel as $N$ grows.

## Depends on

- [Rate-one exponential last-passage time](rate-one-exponential-last-passage-time.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the measure in the orthonormality relation and the product Lebesgue measure $d^k\xi$.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): the $k\times k$ determinants in the series.
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real power](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Distribution function of a real random variable](../../../distributions/distribution-functions/properties-of-distribution-functions/distribution-function-properties.md)
- [Formally orthogonal polynomial family](../../../../Algebra/orthogonal-polynomials/favard-s-theorem/is-formally-orthogonal.md): the functional is integration against the Laguerre weight.

## Proof depends on

- [Finite exponential last-passage law and the Laguerre ensemble](exponential-last-passage-laguerre-law.md)
- [Fredholm determinant formula for gap probabilities](../../../point-processes/determinantal-spectral-processes/fredholm-determinant-gap-probability.md)
- [Change of variables for densities](../../../foundations/laws-of-random-variables-and-identical-distribut/densities-under-a-change-of-variables-normalizin/map-with-density-eq-with-density-abs-det.md)

## Expansion

State the Laguerre density's polynomial-ensemble correlation kernel, the Christoffel–Darboux identity in this orthonormal normalization, and the trace-class gap restriction in edge coordinates. Keep the $q_N$ factor multiplying the kernel in the finite series.

## Sources

- K. Johansson, *Shape Fluctuations and Random Matrices*, Commun. Math. Phys. 209 (2000), 437–476, [DOI](https://doi.org/10.1007/s002200050027), §1, Theorem 1.6 proof, Eq. (1.23), pp. 442–443, including the Laguerre kernel and normalized polynomials immediately after the equation.
