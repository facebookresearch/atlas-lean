# Orthonormality of the rescaled second-kind Chebyshev polynomials

For integers $m,n\ge0$, let $U_m,U_n$ be Chebyshev polynomials of the second kind with $U_0=1$ and $U_1(u)=2u$. With $\rho_{\mathrm{sc}}(x)=\sqrt{4-x^2}/(2\pi)$ for $-2\le x\le2$,

$$
\int_{-2}^{2} U_m(x/2)U_n(x/2)\,\rho_{\mathrm{sc}}(x)\,dx
=\begin{cases}1 & m=n,\\ 0 & m\ne n.\end{cases}
$$

The integral uses Lebesgue measure and includes the constant polynomial when either index is zero.

## Depends on

- [Definition of the Chebyshev polynomials of the second kind](../../../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-second-kind/chebyshev-u.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Proof depends on

- [Evaluation at the mean of a reciprocal pair](../../../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-second-kind/chebyshev-u-reciprocal-pair.md): use the conjugate unit complex numbers at angles strictly between zero and $\pi$.

## Expansion

Check the source for the radius and the probability normalization of the semicircle law. Separate orthonormality from the question of completeness.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, DOI 10.1002/cpa.21624. The identity here is derived from the linked polynomial conventions.
