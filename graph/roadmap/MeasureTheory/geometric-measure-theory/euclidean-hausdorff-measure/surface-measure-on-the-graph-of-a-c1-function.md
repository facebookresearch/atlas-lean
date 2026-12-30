# Surface measure on the graph of a C¹ function

Let $n\ge1$, let $U\subseteq\mathbb R^n$ be open and let $\varphi:U\to\mathbb R$ be continuously differentiable, with graph $\Gamma=\{(x,\varphi(x)):x\in U\}\subseteq\mathbb R^{n+1}$. Let $\mathcal H^n$ be the [normalized Hausdorff measure](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure.md), which agrees with Lebesgue measure on $\mathbb R^n$. For every Borel function $h:\Gamma\to[0,\infty]$

$$
\int_\Gamma h\,d\mathcal H^n=\int_Uh(x,\varphi(x))\sqrt{1+|\nabla\varphi(x)|^2}\,dx ,
$$

and the same holds for every Borel function $h:\Gamma\to\mathbb R$ for which one of the two sides converges absolutely.

In particular let $\omega$ be a unit vector in $\mathbb R^{n+1}$, let $D$ be the open unit ball of the hyperplane $\omega^\perp$ with its Lebesgue measure $dw$, and let $\sigma$ be the surface measure on the unit sphere $S^n$. Then for every Borel function $h$ on the open hemisphere $\{\theta\in S^n:\theta\cdot\omega>0\}$ with values in $[0,\infty]$, and for every real Borel function $h$ there for which one of the two sides converges absolutely,

$$
\int_{\theta\in S^n,\ \theta\cdot\omega>0}h(\theta)\,d\sigma(\theta)=\int_Dh\bigl(w+\sqrt{1-|w|^2}\,\omega\bigr)\frac{dw}{\sqrt{1-|w|^2}} .
$$

## Depends on

- [Normalized Hausdorff measure](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md), for $\sigma$

## Proof depends on

- [Hausdorff measure on an embedded C¹ submanifold](hausdorff-measure-on-an-embedded-c1-submanifold.md), with the parametrization $x\mapsto(x,\varphi(x))$
- [Matrix determinant lemma in column-times-row form](../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/matrix-determinant-lemma/det-add-replicate-col-mul-replicate-row.md), for the density
- [Monotone convergence theorem with suprema](../../integration/monotone-convergence-theorem/lintegral-i-sup.md), for the passage from Borel sets to Borel functions through simple functions
- [An isometry preserves the measure of every image](../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/measure-of-an-isometric-image.md), for the direction $\omega$ in place of the last coordinate axis

## Expansion

Compare the formula with the application of the area formula to graphs in the book cited below.

## Sources

- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition, CRC Press, 2015, Section 3.3, the application of the area formula to the surface area of a graph (not read; unverified).
- The form for functions, the case of a hemisphere and the proof are derived here.
