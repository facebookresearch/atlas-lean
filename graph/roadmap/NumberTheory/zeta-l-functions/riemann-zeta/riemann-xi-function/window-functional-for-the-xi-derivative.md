# The window functional for the xi derivative and its value for the flat window

Let $v:[-\tfrac12,\tfrac12]\to\mathbb R$ be continuous with $\int v\ne0$, and let $\lambda>0$. With the [density series](density-series-for-xi-derivative-windows.md) $D_1(s)=s-4s^2+\sum_{j\ge1}a_js^{2j+1}$, $a_j=2\cdot4^j(j-1)!/(2j)!$, put

$$
A_v(r)=\int_{-1/2}^{1/2-r}v(s)v(s+r)\,ds\quad(0\le r\le1),\qquad
\kappa_1(\lambda,v)=\frac{\int_{-1/2}^{1/2}v(s)^2\,ds+2\lambda\int_0^1D_1(\lambda r)A_v(r)\,dr}{\lambda\bigl(\int_{-1/2}^{1/2}v(s)\,ds\bigr)^2} .
$$

1. $A_v$ is continuous on $[0,1]$, so the integrals converge, and $\kappa_1(\lambda,v)$ is a real number that depends continuously on $\lambda>0$.
2. For the flat window $v=1$ one has $A_1(r)=1-r$ and

    $$
    \kappa_1(\lambda,1)=\frac1\lambda+\frac\lambda3-\frac{2\lambda^2}3+\sum_{j\ge1}\frac{a_j\,\lambda^{2j+1}}{(j+1)(2j+3)} .
    $$

3. $1.14161<\kappa_1(1,1)<1.14162$. So $2-\kappa_1(1,1)>0.85838$ and $\tfrac32-\tfrac12\kappa_1(1,1)>0.92919$, and both inequalities also hold for $\kappa_1(\lambda,1)$ in place of $\kappa_1(1,1)$ if $\lambda<1$ is close enough to $1$.

The two decimals are those of the [fixed-window bounds](xi-derivative-fixed-window-bounds-and-margin.md) for the flat window.

## Depends on

- [The density series for windows on the zeros of the xi derivative](density-series-for-xi-derivative-windows.md)

## Proof depends on

- [The density series for windows on the zeros of the xi derivative](density-series-for-xi-derivative-windows.md), for the uniform convergence and the tail bound
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md), for the continuity of $A_v$ with its moving endpoint

## Expansion

A good expansion adds the value for the quartic window $v(s)=1-\tfrac7{100}(2s)^2-\tfrac{51}{200}(2s)^4$, for which $A_v$ is a polynomial of degree $9$. Look for a published form of the functional.

## Sources

- D. W. Farmer, S. M. Gonek and Y. Lee, *Pair correlation of the zeros of the derivative of the Riemann ξ-function*, Journal of the London Mathematical Society (2) 90 (2014), 241–269 (not read; unverified): background, for proportions of simple zeros of $\xi'$ from pair correlation.
- The three items and their proofs are derived here.
