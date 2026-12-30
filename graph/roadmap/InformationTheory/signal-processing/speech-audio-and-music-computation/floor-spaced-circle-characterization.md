# Balanced clockwise distances characterize floor-spaced sets

Let $m\ge n\ge 2$ be integers and let $B=\{b_0<\cdots<b_{n-1}\}\subseteq\{0,1,\ldots,m-1\}$. Place the $m$ labels in increasing clockwise order on a circle of circumference $m$, one unit apart. Read subscripts on $b$ modulo $n$ and take each remainder modulo $m$ in $\{0,1,\ldots,m-1\}$. Then

$$ (b_{j+\ell}-b_j)\bmod m\in\{\lfloor \ell m/n\rfloor,\lceil \ell m/n\rceil\}\qquad(0\le j<n,\ 1\le\ell<n) $$

if and only if there is an integer $c$ such that

$$ B=\{(c+\lfloor jm/n\rfloor)\bmod m:0\le j<n\}. $$

## Depends on

None.

## Proof depends on

- [The coprime clockwise step has distinct multiples](coprime-clockwise-step-distinctness.md)

## Sources

- E. D. Demaine, F. Gomez-Martin, H. Meijer, D. Rappaport, P. Taslakian, G. T. Toussaint, T. Winograd and D. R. Wood, "The distance geometry of music", Computational Geometry 42(5) (2009), 429–454, doi:10.1016/j.comgeo.2008.04.005; arXiv:0705.4085v1, Section 4.1, Algorithm Clough-Douthett and Theorem 4.1, conditions (B) and (⋆); Section 4.2, proof of (B) implies (⋆); Section 4.3, Theorem 4.5.
