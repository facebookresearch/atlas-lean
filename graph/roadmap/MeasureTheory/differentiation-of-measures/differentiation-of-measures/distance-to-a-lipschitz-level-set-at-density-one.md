# Distance to a Lipschitz level set at a point of density one

Let $n\ge1$ and let $u:\mathbb R^n\to\mathbb R$ be Lipschitz, so $|u(y)-u(z)|\le L|y-z|$ for all $y,z$ and some finite $L$. Let $A=\{z:u(z)=t\}$ for some $t\in\mathbb R$. Fix $x\in A$ at which $A$ has Lebesgue density one, meaning that

$$
 \lim_{r\downarrow0}\frac{|A\cap B(x,r)|}{|B(x,r)|}=1.
$$

Here $B(x,r)$ is the open Euclidean ball and $|E|$ denotes Lebesgue volume. Then

$$
 \lim_{r\downarrow0}\frac{1}{r}\sup_{y\in B(x,r)}\operatorname{dist}(y,A)=0,
 \qquad \operatorname{dist}(y,A)=\inf_{z\in A}|y-z|.
$$

Write $D(r)$ for the displayed supremum. Kinnunen uses $d(r)=D(r)+r^2$ and asserts that $d(r)/r\to0$. This is the same limit since $d(r)/r=D(r)/r+r$. The buffer makes $d(r)$ strictly larger than $\operatorname{dist}(y,A)$ for every $y\in B(x,r)$, so one may choose $z\in A$ with $|y-z|<d(r)$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md): use the distance defined by the infimum over the nonempty set $A$. Since $x\in A$, the distances on $B(x,r)$ lie between zero and $r$; thus their supremum is finite.

## Proof depends on

- [Lebesgue measure under an invertible affine map](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md): translation and dilation give $|B(y,cr)|/|B(x,2r)|=(c/2)^n$ for positive $c,r$.
- [The Euclidean unit ball has positive volume](../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-unit-ellipsoid-pos.md) and [The Euclidean unit ball has finite volume](../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-unit-ellipsoid-lt-top.md): the linked bounds are for the closed ball. The open unit ball lies between the closed balls of radii $1/2$ and $1$, so its volume too is finite and positive by scaling.
- [Monotonicity of a measure](../../measures/measures-and-countable-additivity/measures/measure-mono.md) and [Finite additivity of a measure](../../measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md): if $y\in B(x,r)$ has distance greater than $cr$ from $A$, with $0<c<1$, the triangle inequality puts $B(y,cr)$ inside $B(x,2r)\setminus A$. This forces the complementary volume fraction in $B(x,2r)$ to be at least $(c/2)^n$, contrary to density one if this happens for arbitrarily small $r$.

## Related topics

- [Porosity on balls](../../../Analysis/harmonic-analysis/fourier-transform/fractal-uncertainty-principle/porous-on-balls.md): porosity on balls asks for a missing ball of fixed relative size throughout a range of scales and centers.
- [Lebesgue differentiation theorem for doubling measures](lebesgue-differentiation-theorem/ae-tendsto-average.md): differentiation of the indicator gives density one almost everywhere in a measurable set; here density one is assumed at the specified point.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.4, proof of Lemma 3.39, (3.40) and the next two displays, p. 83](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=86). Equation (3.40) gives density one. The next two displays give the buffered distance limit as a step toward the almost-everywhere vanishing of the gradient. The missing-ball comparison verifies that step; it is not written out in the book.
- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.5, Definition 2.36, p. 53](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=56) (density point) and [§1.1, Example 1.4, p. 3](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=6) (Euclidean ball volumes).
