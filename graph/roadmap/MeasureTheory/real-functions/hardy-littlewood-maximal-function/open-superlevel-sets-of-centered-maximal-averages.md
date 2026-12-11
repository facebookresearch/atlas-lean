# Open superlevel sets of centered maximal averages

Let $n\ge1$ and let $f$ be Lebesgue measurable on $\mathbb R^n$ with $|f|$ integrable on every compact subset. For $x\in\mathbb R^n$ define

$$
 Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(y)|\,dy,
$$

where $B(x,r)$ is the open Euclidean ball and $|B(x,r)|$ is its Lebesgue volume. The supremum may be infinite. The function $Mf$ is lower semicontinuous: for every real $\lambda$, the set $\{x:Mf(x)>\lambda\}$ is open. In particular $Mf$ is Lebesgue measurable.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Spatial mean](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/supremum.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Measurable function](../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): the radius-$r$ ball has volume $|B(0,1)|r^n$. Starting with an average strictly above $\lambda$, keep its numerator fixed and increase the radius in the denominator slightly; the strict inequality persists.
- [Monotonicity of the integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): if $s>r$ is the enlarged radius and $|x'-x|<s-r$, then $B(x,r)\subset B(x',s)$. The integral of $|f|$ on the new ball can only be larger than the original numerator.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.1, Lemma 2.5 and proof, p. 36](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=39); [Definition 2.1, pp. 33–34](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=36) (centered open balls), and [§1.1, Example 1.4, p. 3](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=6) (ball volume).
