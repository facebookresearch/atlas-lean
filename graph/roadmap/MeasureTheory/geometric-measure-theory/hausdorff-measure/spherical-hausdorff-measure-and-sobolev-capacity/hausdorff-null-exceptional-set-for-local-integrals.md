# Hausdorff-null exceptional set for local integrals

Let $0<s<n$ and let $f$ be locally Lebesgue integrable on $\mathbb R^n$. The set

$$
E=\left\{x\in\mathbb R^n:\limsup_{r\downarrow0}\frac{1}{r^s}\int_{B(x,r)}|f(y)|\,dy>0\right\}
$$

has $\mathcal S^s(E)=0$, where $B(x,r)$ is the open Euclidean ball and $\mathcal S^s$ uses covers by balls weighted by their radii to the power $s$. Here $f$ is Lebesgue measurable and $\int_K |f(y)|\,dy<\infty$ for every compact $K\subseteq\mathbb R^n$.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): defines the real powers appearing in the statement.
- [Spherical Hausdorff measure from ball radii](spherical-hausdorff-measure-from-ball-radii.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Limit superior in $[0,\infty]$ as $r\downarrow 0$](../../../../Topology/ordered-topological-spaces/limit-superior-along-a-filter/the-infimum-of-eventual-upper-bounds.md)

## Proof depends on


- [Lebesgue differentiation theorem for doubling measures](../../../differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): at Lebesgue points of $|f|$, the scaled integral tends to zero because $n-s>0$.
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): combines null sets for countably many positive thresholds, and then the truncations of $f$ to balls of increasing radius.
- [Compactness of closed Euclidean balls (Heine–Borel)](../../../../Topology/metric-spaces/heine-borel.md)
- [Fivefold covering of a bounded union of open balls by dilates of a countable disjoint subfamily](../../../differentiation-of-measures/fivefold-covering-by-disjoint-open-balls.md)
- [Volume bound for disjoint balls with large local integrals](volume-bound-for-disjoint-balls.md)
- [Agreement of the real and lower integrals of a nonnegative integrable function](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [Absolute continuity of the finite lower integral on sets of small measure](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/small-set-integral.md)
- [Integral decay over disjoint balls with shrinking radius bounds](integral-decay-over-disjoint-balls.md)
- [Spherical content bound for a fivefold ball cover](spherical-content-bound-for-fivefold-cover.md)

## Expansion

Countable subadditivity of the radius-weighted spherical Hausdorff measure on arbitrary subsets of $\mathbb R^n$: for every sequence $(A_j)_{j\ge 1}$ of such sets,

$$
\mathcal S^s\left(\bigcup_{j=1}^\infty A_j\right)\le \sum_{j=1}^\infty \mathcal S^s(A_j).
$$

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.2, Lemma 4.16, pp. 101–103](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104), with the ball-cover convention in [§4.2, Definition 4.15, p. 101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104).
