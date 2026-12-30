# The generator of the homogenization kernel

Let $\rho_{\mathrm{sc}}(x)=\frac{1}{2\pi}\sqrt{4-x^2}$ on $[-2,2]$ be the [semicircle density](../semicircle-pdfreal.md), let $U_n$ be the [Chebyshev polynomials of the second kind](../../../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-second-kind/chebyshev-u.md), and let $p_s$, $s>0$, be the [homogenization kernel](homogenization-kernel-in-the-chebyshev-basis.md). For a polynomial $f$ with complex coefficients and $x\in(-2,2)$ let

$$
(\mathcal Kf)(x)=\mathrm{p.v.}\!\int_{-2}^{2}\frac{f(x)-f(y)}{(x-y)^2}\,\rho_{\mathrm{sc}}(y)\,dy,
$$

the limit for $\varepsilon\to0^+$ of the integral over $\{y\in(-2,2):|x-y|>\varepsilon\}$.

1. The limit exists, and $\mathcal K\,U_n(\cdot/2)=\frac n2\,U_n(\cdot/2)$ for every integer $n\ge0$. So $\mathcal K$ maps the polynomials of degree at most $d$ to themselves, for every $d\ge0$.
2. For a polynomial $f$ let $u_0=f$ and $u_s(x)=\int_{-2}^2p_s(x,y)f(y)\,\rho_{\mathrm{sc}}(y)\,dy$ for $s>0$. Then $u_s$ is a polynomial of degree at most $\deg f$ in $x$, and

    $$
    \partial_su_s=-\mathcal K u_s\qquad(s\ge0).
    $$

So $p_s$ is the kernel of $e^{-s\mathcal K}$ on polynomials with respect to the measure $\rho_{\mathrm{sc}}(y)\,dy$.

## Depends on

- [The homogenization kernel is diagonal in the Chebyshev polynomials of the second kind](homogenization-kernel-in-the-chebyshev-basis.md)
- [Definition of the Chebyshev polynomials of the second kind](../../../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-second-kind/chebyshev-u.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Proof depends on

- [Principal-value integrals of Chebyshev polynomials (Glauert's integrals)](../../../../../Physics/fluid-mechanics/thin-airfoil-theory/glauert-principal-value-integral.md)

## Expansion

First compare the operator $\mathcal K$ and the functions on which it is considered with the cited lemma. A good expansion adds the extension of $\mathcal K$ from polynomials to the functions which the comparison with the discrete propagator uses.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 3, Lemma 3.1 and equation (3.23) (not read; unverified), for the operator and the kernel of its semigroup.
- The statement for polynomials and the proof given with this page are derived here.
