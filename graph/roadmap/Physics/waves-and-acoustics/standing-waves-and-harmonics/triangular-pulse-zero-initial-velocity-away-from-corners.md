# Zero initial velocity away from the triangular pulse corners

**Lemma (Lebl, §4.8.2, equation (4.17) and Example 4.8.1, pp. 253–254).** Let $f$ be the triangular displacement on $[0,1]$ that is zero outside $[0.45,0.55]$ and joins $(0.45,0)$, $(0.5,1)$, and $(0.55,0)$ by line segments. Let $F$ be its odd $2$-periodic extension, and set $u(x,t)=\tfrac12(F(x-t)+F(x+t))$ for $x\in[0,1]$ and $t\ge 0$. For every $x\in[0,1]$ other than $0.45$, $0.5$, and $0.55$, the right time derivative at $t=0$ is zero.

At each such $x$, $F$ is differentiable: the triangular profile is affine between its corners, and the zero pieces extend across the endpoints by oddness and periodicity. In the time-derivative calculation following (4.17), the two displacement terms contribute $-F'(x)/2$ and $F'(x)/2$ at $t=0$. They cancel.

## Depends on

- [Odd periodic extension of fixed-end string data](odd-periodic-extension-of-fixed-end-data.md)
- [D'Alembert's formula for the wave equation on the line](../../../Analysis/partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12, §4.8.2, equation (4.17) and the initial time-derivative calculation, p. 253; Example 4.8.1, p. 254, for the triangular displacement and the zero-velocity formula.
