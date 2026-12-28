# Radial parametrization of a smooth compact convex boundary

Let $C\subseteq\mathbb R^3$ be compact and convex with nonempty interior and smooth embedded boundary. Fix $o$ in the interior. Write $S^2$ for the sphere of unit vectors in $\mathbb R^3$, and for each $u\in S^2$ let $\rho(u)>0$ be the distance from $o$ to the boundary point on the ray in direction $u$. Then $\rho$ is smooth and the map

$$
S^2\longrightarrow \partial C,\qquad u\longmapsto o+\rho(u)u
$$

is a diffeomorphism with inverse $x\mapsto (x-o)/\|x-o\|$. The ray is transverse at its endpoint, meaning its direction is outside the tangent plane there.

## Depends on

- [Convexity as a condition on the whole set](../../convex-set.md)
- [A ray from an interior point meets a compact convex boundary once](unique-ray-endpoint-from-interior.md)
- [Tangent plane of a smooth embedded surface](../../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/tangent-plane-of-an-embedded-surface.md)

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)
- [Injective derivative in equal dimensions gives a local diffeomorphism](../../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-injective-mfderiv.md)
- [A bijective local diffeomorphism is a diffeomorphism](../../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/local-diffeomorphism/bijective-local-diffeo-is-a-diffeomorphism.md)

## Expansion

A good expansion starts by checking the statement against Theorem 12.14 and Exercise 12.15(b) of the source below. It then has a page for the transversality
of the ray at its endpoint, by a supporting plane, and one for the derivative of $x\mapsto (x-o)/\|x-o\|$ on the tangent plane.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), arXiv:2012.11814v7, §12D, Theorem 12.14 and Exercise 12.15(b), p. 108, with its semisolution, p. 197 (not read; unverified).
