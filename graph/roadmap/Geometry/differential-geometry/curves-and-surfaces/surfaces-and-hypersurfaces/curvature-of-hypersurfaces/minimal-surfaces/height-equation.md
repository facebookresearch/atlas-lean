# The height equation and Scherk’s graph

When a surface is the graph of a smooth height $h$, changing $h$ without changing its boundary trace gives vertical test variations. The resulting flux depends only on the slope. Scherk’s example separates the two slope variables and exhibits an embedded minimal graph whose height has no finite continuous extension to the boundary of its square.

## Expansion

- On the closure of a bounded smooth planar domain $D$, prescribe $h|_{\partial D}$ and put $W=(1+|\nabla h|^2)^{1/2}$. For a smooth height the area is $\int_D W\,dx\,dy$; in a direction $\eta\in C_c^\infty(D)$ its derivative is $\int_D (\nabla h/W)\cdot\nabla\eta\,dx\,dy$.
- Integrating by parts gives stationarity under all these tests if and only if $\operatorname{div}(\nabla h/W)=0$ throughout $D$. Indeed, extend the compactly supported product $\eta\nabla h/W$ by zero: each partial derivative in its divergence integrates to zero by one-variable integration along lines. If the continuous divergence of $\nabla h/W$ had a strict sign near a point, a nonnegative bump positive there would give a nonzero pairing. For the upward unit normal and $b_{ij}=\langle X_{ij},N\rangle$, this divergence is $2H$, not $H$. Thus vertical tests suffice to detect minimality of a graph.
- Clearing the positive denominator $W^3$ gives $(1+h_y^2)h_{xx}-2h_xh_yh_{xy}+(1+h_x^2)h_{yy}=0$. It is this equation, rather than the linear Laplace equation on the height, that applies in horizontal coordinates.
- On $Q=(-\pi/2,\pi/2)^2$, the level equation $e^z\cos x=\cos y$ has the single height $h=\log(\cos y/\cos x)$. Its graph is embedded by projection onto $Q$. The slopes $(\tan x,-\tan y)$ give $h_{xy}=0$, $h_{xx}=\sec^2 x$ and $h_{yy}=-\sec^2 y$, so the two pure-derivative terms cancel.
- At an interior point of an $x=\pm\pi/2$ side the height tends to $+\infty$; on the open $y=\pm\pi/2$ sides it tends to $-\infty$. At each corner the ratio of the two cosines can tend to any prescribed positive number. The finite limits there fill a vertical line in the closure, not in the graph over $Q$.

## Depends on

- [Area variation with the boundary held fixed](area-variation.md)
- [Smooth compactly supported test functions](../../../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Interchanging the coordinate integrations](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): Fubini first identifies the plane integral of each compactly supported partial derivative with its iterated integral; choose the order with the differentiated variable innermost, where the fundamental theorem of calculus applies.
- [Smooth localised test functions](../../../../../../Analysis/distributions/test-function-partition-of-unity.md) (apply the construction to a one-point compact set in a sign neighbourhood)

## Sources

- The mathlib Community, [Fubini’s product-integral formulas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L438-L468), for the passage from planar measure to the two possible orders of integration.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §8.5, pp. 336–338, equation (62); p. 340, example (4). The boundary limits follow from the height formula on the indicated open square.
