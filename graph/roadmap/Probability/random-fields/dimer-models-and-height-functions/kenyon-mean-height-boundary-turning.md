# Limiting mean domino height from boundary turning

Let $U\subset\mathbb C$ be a bounded smooth Jordan domain and $d_0\in\partial U$. Use simply connected Temperleyan approximants $P_\varepsilon$ of mesh $\varepsilon\downarrow0$: the corner squares of the original polyomino have type $B_1$ (square-centre parity $(0,1)$), the removed outer boundary square of that type is within $O(\varepsilon)$ of $d_0$, and the approximation follows the directed tangent and local straight-boundary conventions of §5.3. The tilings are uniform and the heights on square corners use the integer Thurston normalization. In the setup of §6.2 the height is fixed on the outer boundary, using an auxiliary reference corner near a point $b\ne d_0$ on a horizontal boundary segment with the interior above it.

For $x\in\partial U\setminus\{d_0\}$, let $\theta(x)$ be the total signed turning, in radians, of the boundary tangent on the counterclockwise boundary arc from $d_0$ to $x$. For an interior point $z$ and corners $z^\varepsilon$ within $O(\varepsilon)$ of it (with the lower-left-corner parity of §6.2), the limit of the mean $\mathbb E h_\varepsilon(z^\varepsilon)$, up to an additive constant fixed by the height normalization, is the value at $z$ of the harmonic function on $U$ with boundary data

$$
x\longmapsto \frac{2}{\pi}\theta(x).
$$

The boundary data are read away from $d_0$, where they are discontinuous. This is an interior limiting mean, not a statement about convergence of random point heights or about continuous boundary values at the removed square.

## Depends on

- [Thurston’s integer domino height](thurston-dimer-height-function.md)

## Proof depends on

- [Kenyon’s determinantal local statistics](kenyon-local-statistics-and-inverse-kasteleyn-formula.md)
- [Asymptotics of Kenyon’s inverse Kasteleyn coupling function](kenyon-discrete-harmonic-coupling-function-asymptotics.md)

## Expansion

State and link the flat-boundary contribution for an outer reference corner and the integral of the regular diagonal of $F_+=F_0+F_1$, as computed in §6.2, pp. 788–790. The regular diagonal uses the pole-subtracted form of Theorem 13, not just convergence of the inverse matrix at distinct interior points. State the transformation of that regular part under a conformal map from §6.2, pp. 789–790, and the resulting boundary-value identification of Theorem 23.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, §5.3, pp. 774–775 (approximation); §6.2, pp. 788–790 (flat-reference computation, diagonal regular part and boundary turning); Theorem 23, p. 790, including the additive constant and the discontinuity at the mark.
- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137; [author’s version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), §1, Remark 1, p. 2 of the author’s version, for the same mean-height statement.
