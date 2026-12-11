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

This bounds the distance to $A$ uniformly over the whole shrinking ball, including points not in the level set. In the proof of Lemma 3.39, Kinnunen adds $r^2$ to this supremum to choose a nearby point of $A$ with a strict distance bound; after division by $r$ the extra term tends to zero.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/supremum.md)

## Related topics

- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md): the distance function used here is 1-Lipschitz; that alone gives only a bound of order $r$.
- [Porosity on balls](../../../Analysis/harmonic-analysis/fourier-transform/fractal-uncertainty-principle/porous-on-balls.md): porosity on balls asks for a missing ball of fixed relative size throughout a range of scales and centers.
- [Lebesgue differentiation theorem for doubling measures](lebesgue-differentiation-theorem/ae-tendsto-average.md): differentiation of the indicator gives density one almost everywhere in a measurable set; here density one is assumed at the specified point.

## Expansion

Attach the missing-ball volume comparison justifying the passage from (3.40) to the distance limit in the proof of Kinnunen’s Lemma 3.39.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.4, proof of Lemma 3.39, (3.40) and the next two displays, p. 83](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=86). Equation (3.40) states the density hypothesis; the distance limit is asserted immediately below it.
- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.5, Definition 2.36, p. 53](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=56) (density point) and [§1.1, Example 1.4, p. 3](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=6) (Euclidean ball volumes).
