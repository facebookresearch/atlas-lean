# A smooth strictly convex boundary is a graph along a recession direction

Let $C\subsetneq\mathbb R^3$ be a closed, unbounded, strictly convex set with nonempty interior and connected smooth embedded boundary. Strict convexity means that the open segment between any two distinct points of $C$ lies in its interior. Let $e$ be a unit recession direction, so $x+te\in C$ for all $x\in C$ and $t\ge 0$. Write $e^\perp$ for the plane of vectors perpendicular to $e$.

The orthogonal projection of $C$ onto $e^\perp$ is a nonempty open convex set $U$. There is a smooth convex function $h\colon U\to\mathbb R$ such that

$$
C=\{v+te:v\in U,\ t\ge h(v)\},
\qquad
\partial C=\{v+h(v)e:v\in U\}.
$$

Each line $v+\mathbb R e$ with $v\in U$ meets $\partial C$ at the displayed point, and $e$ is outside the tangent plane there. For every $v_0$ in the boundary of $U$ in $e^\perp$, the height $h(v)$ tends to $+\infty$ as $v$ tends to $v_0$ within $U$.

## Depends on

- [Strict convexity as an interior condition on positive mixtures](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/strict-convexity-of-a-set/positive-mixtures-of-distinct-points.md)
- [Tangent plane of a smooth embedded surface](../../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/tangent-plane-of-an-embedded-surface.md)

## Proof depends on

- [A ray direction propagates throughout a closed convex set](ray-direction-propagates-in-closed-convex-set.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)
- [Injective derivative in equal dimensions gives a local diffeomorphism](../../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-injective-mfderiv.md)

## Expansion

A good expansion starts by checking the statement against Theorem 12.16 and Exercise 12.17(b)–(e) of the source below. It then has pages for

- the lines parallel to $e$: each one that meets $C$ meets it in a half-line whose end point is on the boundary;
- the open projection $U$ and the smoothness of the height $h$, by the inverse function theorem;
- the growth of $h$ at the boundary of $U$.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), arXiv:2012.11814v7, §12D, Theorem 12.16, p. 108, and Exercise 12.17(b)–(e), p. 109, with its semisolution, p. 197 (not read; unverified).
