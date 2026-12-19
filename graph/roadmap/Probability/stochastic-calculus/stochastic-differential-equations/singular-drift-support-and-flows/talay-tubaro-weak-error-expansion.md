# Talay-Tubaro expansion of the weak Euler error

The weak error of the Euler–Maruyama scheme admits an expansion $C_f h+O(h^2)$ in the step size, so Richardson extrapolation doubles the weak order.

**Theorem (Talay–Tubaro).** Let $b:\mathbb R^d\to\mathbb R^d$ and $\sigma:\mathbb R^d\to\mathbb R^{d\times m}$ be $C^\infty$ with bounded derivatives of all orders $\ge1$, let $X$ solve $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$, $X_0=x$, and for $T>0$ and $n\ge1$ let $X^h$ be the Euler–Maruyama approximation with step $h=T/n$. Let $f:\mathbb R^d\to\mathbb R$ be $C^\infty$ with all derivatives of polynomial growth. Then there is a constant $C_f$, independent of $h$ and given by an explicit time integral of expectations of derivatives of $u(t,y)=\mathbb E f(X^{y}_{T-t})$ along $X$, such that

$$\mathbb E f(X^h_T)-\mathbb E f(X_T)=C_f\,h+O(h^2)\qquad(h\to0).$$

Consequently $2\,\mathbb E f(X^{h/2}_T)-\mathbb E f(X^h_T)-\mathbb E f(X_T)=O(h^2)$.

## Expansion

Represent the weak error as a telescoping sum of one-step local errors evaluated on the backward Kolmogorov solution u. Expand each local error by Ito-Taylor expansion to second order in h, identifying the leading term as h times an expectation of a differential operator applied to u. Show the remainder is O(h^2) using polynomial moment bounds for the scheme and smoothness of u. Summing the leading terms gives a Riemann sum converging to C_f with error O(h).

## Depends on

- [Strong convergence of the Euler–Maruyama scheme](../../../../Analysis/numerical-analysis/numerical-methods-for-stochastic-differential-equations/euler-maruyama-strong-convergence.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)

## Proof depends on

- [Feynman–Kac representation for linear parabolic PDEs](../feynman-kac-and-stroock-varadhan/feynman-kac-parabolic-pde-representation.md)
- [Itô's formula for Itô processes with bounded coefficients](../../it-s-formula/ito-formula-for-ito-processes-with-bounded-coeff.md)

## Sources

- D. Talay and L. Tubaro, Expansion of the global error for numerical schemes solving stochastic differential equations, Stochastic Analysis and Applications 8 (1990), 483-509, <https://doi.org/10.1080/07362999008809220>.
