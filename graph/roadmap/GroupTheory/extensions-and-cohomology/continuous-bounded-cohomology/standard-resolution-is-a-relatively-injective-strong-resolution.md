# The standard complex is a relatively injective strong resolution

Let $G$ be a locally compact second countable Hausdorff group, as on the pages that define the modules and resolutions used here, and $V$ a [Banach $G$-module](banach-g-module-and-coefficient-module.md), not necessarily continuous. For $n\ge0$ let $C_{\mathrm b}(G^{n+1},V)$ be the Banach $G$-module of [continuous bounded maps](continuous-bounded-cohomology-of-locally-compact-groups.md) $G^{n+1}\to V$ with the supremum norm, the action $(g\cdot f)(g_0,\dots,g_n)=g\cdot f(g^{-1}g_0,\dots,g^{-1}g_n)$ and the homogeneous coboundary $\delta^n$, and let $\varepsilon\colon V\to C_{\mathrm b}(G,V)$ map $v$ to the constant function $v$. Then

$$
0\longrightarrow V\xrightarrow{\ \varepsilon\ }C_{\mathrm b}(G,V)\xrightarrow{\ \delta^0\ }C_{\mathrm b}(G^2,V)\xrightarrow{\ \delta^1\ }\cdots
$$

is a [relatively injective strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md) of $V$:

1. the augmented complex is exact;
2. every $C_{\mathrm b}(G^{n+1},V)$ is relatively injective;
3. its subcomplex of continuous vectors is an admissible resolution of the continuous vectors of $V$.

## Depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)

## Proof depends on

- [Is Admissible iff exists left Inverse](is-admissible-iff-exists-left-inverse.md), for the left inverse of an injective admissible morphism
- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for left invariance and positivity on open sets
- [Urysohn's lemma](../../../Topology/general-topology/urysohn-lemma.md), for a nonzero compactly supported continuous function
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Generalized tube lemma](../../../Topology/compactness/generalized-tube-lemma.md), for the continuity of the averaged cochains
- [Passing a continuous linear map through a Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md), for moving the action of $G$ under the integral

## Expansion

First compare the statement with the cited works, in particular their hypotheses on $G$. A good expansion gives the three items a page each; the third uses a contracting homotopy obtained by averaging against a compactly supported probability density for Haar measure.

## Sources

- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626), for the standard resolution.
- The statement in this form and its proof are derived here.
