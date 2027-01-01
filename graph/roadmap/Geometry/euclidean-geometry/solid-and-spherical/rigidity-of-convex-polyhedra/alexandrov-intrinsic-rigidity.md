# Alexandrov's uniqueness theorem

Let $P$ and $P'$ be convex polytopes in $\mathbb{R}^3$, both with nonempty interior.
Write $S=\partial P$ and $S'=\partial P'$. On either surface $T$, the intrinsic
metric $d_T(x,y)$ is the infimum of the Euclidean lengths of continuous paths
in $T$ joining $x$ to $y$.

Suppose there is a map $\varphi:S\to S'$ such that

$$
d_{S'}(\varphi(x),\varphi(y))=d_S(x,y) \qquad (x,y\in S).
$$

Then there is an isometry $g$ of $\mathbb{R}^3$ with $g(S)=S'$.

The hypothesis prescribes neither surjectivity nor a correspondence of faces.
The conclusion concerns the two surfaces as sets, not a prescribed extension of $\varphi$.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): $P$ and $P'$.
- [Underlying set of a convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/to-set.md): take the boundaries of the two convex hulls.
- [Induced length distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md): apply it to each boundary with the inherited Euclidean distance.
- [Rigid motions](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/isom.md): the ambient isometry may reverse orientation.

## Proof depends on

- [Common refinement under an intrinsic isometry](common-refinement-of-intrinsic-faces.md): obtain matching congruent pieces without identifying the original edges.
- [Cauchy–Alexandrov rigidity for polygonal subdivisions](cauchy-alexandrov-rigidity.md): pass from the congruent pieces to congruence of the surfaces.

## Sources

- ATLAS, *Alexandrov's uniqueness theorem*, revision `bc6cf4c2cea9d33784f537ed21ea49f9606d23c7` (18 December 2026), statement and proof outline. The references below are those of that article.
- I. Pak, [*Lectures on Discrete and Polyhedral Geometry*](https://www.math.ucla.edu/~pak/geompol8.pdf), §27.5, Theorem 27.7 and its reduction to Theorem 27.6 (not read; unverified).
- Wikipedia, *Alexandrov's theorem on polyhedra*, revision 1380650696 (17 October 2026) (not read; unverified).
