# Hausdorff-null exceptional set for local integrals

Let $0<s<n$ and let $f$ be locally Lebesgue integrable on $\mathbb R^n$. The set

$$
E=\left\{x\in\mathbb R^n:\limsup_{r\downarrow0}\frac{1}{r^s}\int_{B(x,r)}|f(y)|\,dy>0\right\}
$$

has $\mathcal S^s(E)=0$, where $B(x,r)$ is the open Euclidean ball and $\mathcal S^s$ uses covers by balls weighted by their radii to the power $s$. Local integrability means that the integral of $|f|$ is finite on every compact subset.

## Depends on

- [Spherical Hausdorff measure from ball radii](spherical-hausdorff-measure-from-ball-radii.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Lebesgue differentiation theorem for doubling measures](../../../differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): at Lebesgue points of $|f|$, the scaled integral tends to zero because $n-s>0$.
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): combines null sets for countably many positive thresholds, and then the truncations of $f$ to balls of increasing radius.

## Expansion

Supply the disjoint-ball selection with fivefold dilates and the absolute-continuity estimate for the integral over the selected balls in Lemma 4.16 (p. 102).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.2, Lemma 4.16, pp. 101–103](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104), with the ball-cover convention in [§4.2, Definition 4.15, p. 101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104).
