# Fixed-noise sensitivity of critical planar percolation crossings

Fix $a,b>0$. Let $f_n$ be the indicator of an open left-to-right crossing at parameter $1/2$, either in the square-lattice bond rectangle $R(\lfloor an\rfloor,\lfloor bn\rfloor)$ or among the triangular-lattice sites whose hexagons intersect $[0,an]\times[0,bn]$. Let $X$ have the independent uniform bit law on the corresponding finite set of bonds or sites. For each fixed $0<\varepsilon<1$, obtain $X^\varepsilon$ by independently resampling each bit with probability $\varepsilon$. Then in each model

$$
\operatorname{Cov}\bigl(f_n(X),f_n(X^\varepsilon)\bigr)\longrightarrow 0
\qquad(n\to\infty).
$$

Taking $a=b=1$ gives square boxes. Theorem 1.1 of Benjamini–Kalai–Schramm separately gives the bond result for boxes with $(n+1)\times n$ vertices, namely $R(n,n-1)$. For fair bits, resampling with probability $\varepsilon$ is equivalent to flipping with probability $\varepsilon/2$. These are fixed positive noise statements, not bounds for noise levels tending to zero.

## Depends on

- [Noise sensitivity and noise stability of Boolean functions](noise-sensitivity-and-noise-stability-of-boolean-functions.md).
- [Left–right crossing event of a rectangle at the origin](../../percolation/crossings/rectangle-crossings-on-the-square-lattice/horizontal-crossing-event.md).
- [Critical bond percolation measure on the square lattice](../../percolation/crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/critical-bond-measure.md).
- [Critical site percolation on the triangular lattice and exploration interface](../../percolation/conformal-invariance-of-percolation/critical-site-percolation-triangular-lattice.md).

## Proof depends on

- [Vanishing squared influences of critical planar crossings](vanishing-squared-influences-of-planar-crossings.md).
- [Benjamini–Kalai–Schramm sum-of-squared-influences criterion](bks-sum-of-squared-influences-theorem.md).

## Proof

The sum of squared influences tends to zero in each of the two crossing models, including the coordinates near sides and corners. Apply the Benjamini–Kalai–Schramm criterion to the corresponding sequence of crossing indicators. The book uses its polynomial-decay version, which the squared-influence bounds also satisfy.

## Sources

- I. Benjamini, G. Kalai, and O. Schramm, [*Noise sensitivity of Boolean functions and applications to percolation*](https://arxiv.org/abs/math/9811157), Publ. Math. IHÉS 90 (1999), 5–43, Theorem 1.1 and §4 for the bond crossing application, and Theorem 1.2 for the general criterion.
- C. Garban and J. E. Steif, [*Noise Sensitivity of Boolean Functions and Percolation*](https://doi.org/10.1017/CBO9781139924160), Cambridge University Press (2015), [authors' text](https://www.math.chalmers.se/~steif/book.pdf), Theorem I.21 and Chapter VI §§1–2, in particular Theorem VI.3 for triangular site percolation and §2.2 for square-lattice bond percolation.
