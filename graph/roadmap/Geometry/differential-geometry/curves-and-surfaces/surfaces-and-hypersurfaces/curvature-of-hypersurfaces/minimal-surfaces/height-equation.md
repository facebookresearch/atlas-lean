# The height equation and Scherk’s graph

When a surface is the graph of a smooth height $h$, changing $h$ without changing its boundary trace gives vertical test variations. The resulting flux depends only on the slope. Scherk’s example separates the two slope variables and exhibits an embedded minimal graph whose height has no finite continuous extension to the boundary of its square.

## Expansion

- The [vertical area derivative](vertical-graph-area-derivative.md) turns stationarity at fixed boundary trace into the [compact-test condition for the graph flux](graph-flux-compact-tests.md). Integration by parts uses the zero extension of the compactly supported product of the test function and the flux: each coordinate derivative integrates to zero by integrating first along that coordinate. A nonnegative test function supported where the continuous divergence has strict sign rules out a nonzero divergence. The [curvature identity](graph-mean-curvature-flux.md) identifies the divergence with $2H$. Since $W^3>0$, the numerator gives the nonlinear minimal-surface equation in horizontal coordinates, not the ordinary Laplace equation for the height.
- For [Scherk’s embedded graph](scherk-square-minimal-graph.md), the slopes are $h_x=\tan x$ and $h_y=-\tan y$. The mixed derivative vanishes, and $h_{xx}=\sec^2 x$ and $h_{yy}=-\sec^2 y$ make the two pure-derivative terms cancel.
- As $(x,y)$ approaches a point of an open side $x=\pm\pi/2$ from within $Q$, the height tends to $+\infty$; on an open side $y=\pm\pi/2$ it tends to $-\infty$. Hence the height has no finite continuous extension to the closed square.
- At any corner, let the inward distances from the two incident sides be $t$ in the $x$ direction and $rt$ in the $y$ direction, for a fixed $r>0$. As $t\downarrow0$, the ratio $\cos y/\cos x=\sin(rt)/\sin t$ tends to $r$. Thus every finite height occurs as a limit at each corner. The whole vertical line above each corner lies in the Euclidean closure, but no point of that line lies in the graph over $Q$.

## Depends on

- [Area variation with the boundary held fixed](area-variation.md)
- [Smooth compactly supported test functions](../../../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on


- [Interchanging the coordinate integrations](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): Fubini first identifies the plane integral of each compactly supported partial derivative with its iterated integral; choose the order with the differentiated variable innermost, where the fundamental theorem of calculus applies.
- [Smooth localised test functions](../../../../../../Analysis/distributions/test-function-partition-of-unity.md) (apply the construction to a one-point compact set in a sign neighbourhood)
- [The area derivative of a vertical graph variation](vertical-graph-area-derivative.md)
- [Compact tests characterize zero graph flux divergence](graph-flux-compact-tests.md)
- [The graph flux divergence equals twice the upward mean curvature](graph-mean-curvature-flux.md)
- [Scherk’s square patch is an embedded minimal graph](scherk-square-minimal-graph.md)

## Sources

- The mathlib Community, [Fubini’s product-integral formulas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L438-L468), for the passage from planar measure to the two possible orders of integration.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §8.5, pp. 336–338, equation (62); p. 340, example (4). The boundary limits follow from the height formula on the indicated open square.
