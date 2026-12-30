# The homogenization kernel is diagonal in the Chebyshev polynomials of the second kind

Let $U_n$ be the [Chebyshev polynomials of the second kind](../../../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-second-kind/chebyshev-u.md), so that $U_n(\cos\theta)\sin\theta=\sin((n+1)\theta)$, and let $\rho_{\mathrm{sc}}(x)=\frac{1}{2\pi}\sqrt{4-x^2}$ on $[-2,2]$ be the [semicircle density](../semicircle-pdfreal.md). For $s>0$ and $x=2\cos\theta$, $y=2\cos\phi$ with $\theta,\phi\in[0,\pi]$ put

$$
p_s(x,y)=\frac{1-e^{-s}}{\bigl|e^{i(\theta+\phi)}-e^{-s/2}\bigr|^2\,\bigl|e^{i(\theta-\phi)}-e^{-s/2}\bigr|^2}.
$$

1. For all $x,y\in[-2,2]$,

    $$
    p_s(x,y)=\sum_{n=0}^\infty e^{-ns/2}\,U_n(x/2)\,U_n(y/2),
    $$

    and the series converges absolutely and uniformly on $[-2,2]^2$.
2. For every integer $n\ge0$ and every $x\in[-2,2]$,

    $$
    \int_{-2}^2 p_s(x,y)\,U_n(y/2)\,\rho_{\mathrm{sc}}(y)\,dy=e^{-ns/2}\,U_n(x/2).
    $$

3. The kernel $p_s$ is continuous, positive and symmetric, $\int_{-2}^2p_s(x,y)\rho_{\mathrm{sc}}(y)\,dy=1$, and $\int_{-2}^2p_s(x,y)\,p_t(y,z)\,\rho_{\mathrm{sc}}(y)\,dy=p_{s+t}(x,z)$ for $s,t>0$ and $x,z\in[-2,2]$.

## Depends on

- [Definition of the Chebyshev polynomials of the second kind](../../../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-second-kind/chebyshev-u.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Proof depends on

None.

## Expansion

First compare the statement with the cited lemma, and look for the place of the sum in item 1 in a text on orthogonal polynomials, where it is a known formula. A good expansion separates the sum of the series, the orthonormality of the functions $U_n(\cdot/2)$ for the semicircle distribution, and the consequences for the kernel.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 3, Lemma 3.1 and equation (3.23) (not read; unverified), for the kernel and its spectral decomposition.
- The formulation and the proof given with this page are derived here.
