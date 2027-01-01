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

- [Bilinear generating function for second-kind Chebyshev polynomials](second-kind-chebyshev-product-series.md)
- [Orthonormality of the rescaled second-kind Chebyshev polynomials](second-kind-chebyshev-semicircle-orthonormality.md)

## Expansion

Check the source for the scale of the time parameter and the range of the kernel identity. Use the product series with $r=e^{-s/2}$, $u=x/2$ and $v=y/2$. For the eigenvalue and composition laws, justify integration of the uniform limits against the semicircle probability measure. No completeness assertion is needed for the composition law.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, DOI 10.1002/cpa.21624.
