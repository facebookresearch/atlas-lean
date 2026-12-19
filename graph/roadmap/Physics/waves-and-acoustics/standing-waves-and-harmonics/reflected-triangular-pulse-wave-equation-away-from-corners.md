# The reflected triangular pulse satisfies the wave equation away from corner characteristics

**Lemma (Lebl, §4.8.1, pp. 252–253; Example 4.8.1, p. 254; §4.8.4, p. 256).** Let $f$ be zero on $[0,1]$ outside $[0.45,0.55]$ and join $(0.45,0)$, $(0.5,1)$, and $(0.55,0)$ by line segments. Let $F$ be the odd $2$-periodic extension of $f$, and let $C$ be the set of corners of $F$, the points where its slope changes. For $0<x<1$ and $t>0$, define $u(x,t)=\tfrac12(F(x-t)+F(x+t))$. At every such point with $x-t\notin C$ and $x+t\notin C$, both second partial derivatives exist and $\partial_t^2u=\partial_x^2u$.

Away from $C$, each argument lies in an open interval on which $F$ is affine. In the characteristic coordinates $\xi=x-t$ and $\eta=x+t$, the profile is therefore locally the smooth sum $F(\xi)/2+F(\eta)/2$. Its mixed partial derivative in $\xi$ and $\eta$ vanishes, which is the wave equation in the characteristic coordinates of §4.8.1 with speed $1$.

## Depends on

- [Odd periodic extension of fixed-end string data](odd-periodic-extension-of-fixed-end-data.md)
- [D'Alembert's formula for the wave equation on the line](../../../Analysis/partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12, §4.8.1, pp. 252–253, for the characteristic-coordinate calculation; §4.8.2, Example 4.8.1, p. 254, for the piecewise-linear data and reflected formula; §4.8.4, p. 256, for the corner limitation.
