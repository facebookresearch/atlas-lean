# Scalar potential equation for unnormalized Kähler–Ricci flow

Let $X$ be a connected compact complex manifold of dimension $n\ge 1$, let $\omega_0$ be a Kähler form (a closed, positive real $(1,1)$-form), and let $\Omega$ be a smooth positive volume form. Write $\partial$ and $\bar\partial$ for the two type components of the exterior derivative. In $i\partial\bar\partial\log\Omega$, the logarithm is taken of the positive density in local holomorphic coordinates; the resulting form is independent of those coordinates. Set $\hat\omega_t=\omega_0+t\,i\partial\bar\partial\log\Omega$. For $0<T\le\infty$, let $u$ be a smooth real function on $[0,T)\times X$ with $u(0,\cdot)=0$ and $\omega_t=\hat\omega_t+i\partial\bar\partial u(t,\cdot)>0$. Then $\partial_t\omega_t=-\operatorname{Ric}(\omega_t)$ on $(0,T)\times X$, with $\operatorname{Ric}(\omega_t)=-i\partial\bar\partial\log(\omega_t^n)$ in the same density convention, if and only if there is a smooth real function $b(t)$ with $b(0)=0$ such that $v=u+b$ satisfies

$$
\partial_t v=\log\frac{(\hat\omega_t+i\partial\bar\partial v)^n}{\Omega},\qquad v(0,\cdot)=0.
$$

Here the powers are exterior powers and the quotient is the ratio of two positive volume forms.

## Depends on

- [Hamilton's Ricci flow equation](../ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)

## Proof depends on

None.

## Sources

- J. Song and G. Tian, "The Kähler–Ricci flow through singularities", Invent. Math. 207 (2017), 519–595, doi:10.1007/s00222-016-0674-4; arXiv:0909.4898v1, §3.1, proof of Theorem 3.1, equation (3.14), and §4.2, equation (4.6).
