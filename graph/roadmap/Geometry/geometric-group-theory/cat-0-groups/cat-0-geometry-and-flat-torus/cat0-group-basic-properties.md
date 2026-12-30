# Basic algebraic and algorithmic properties of CAT(0) groups

Every $\mathrm{CAT}(0)$ group $\Gamma$ is finitely presented with at most quadratic Dehn function, has solvable word and conjugacy problems, has only finitely many conjugacy classes of finite subgroups, and acts by semisimple isometries on any proper $\mathrm{CAT}(0)$ space on which it acts geometrically.

**Theorem (Bridson–Haefliger, Proposition II.6.10(2) and Theorem III.$\Gamma$.1.1).** Let $\Gamma$ act properly discontinuously and cocompactly by isometries on a proper $\mathrm{CAT}(0)$ metric space $(X, d)$. Then:

1. (**Semisimplicity.**) Every element $g \in \Gamma$ acts on $X$ as a semisimple isometry: either elliptic (fixing a point of $X$, which occurs if and only if $g$ has finite order) or hyperbolic (translating along a geodesic axis in $X$).
2. (**Finitely many conjugacy classes of finite subgroups.**) $\Gamma$ has only finitely many conjugacy classes of finite subgroups.
3. (**Finite presentation and quadratic Dehn function.**) $\Gamma$ is finitely presented and satisfies a quadratic isoperimetric inequality ($\delta_\Gamma(n) = O(n^2)$).
4. (**Solvable word and conjugacy problems.**) $\Gamma$ has solvable word problem and solvable conjugacy problem.

## Expansion

Decompose into modular results following Bridson–Haefliger:

1. **Semisimplicity (Proposition II.6.10(2))**: cocompactness and proper discontinuity force the displacement infimum $\inf_{x \in X} d(x, gx)$ to be attained at some point of $X$, ruling out parabolic isometries.
2. **Finitely many conjugacy classes of finite subgroups (Corollary II.2.8(2))**: by the Cartan fixed-point theorem every finite subgroup fixes a point, hence is conjugate into the stabilizer of a point in a compact set $K$ whose $\Gamma$-translates cover $X$; properness of the action yields only finitely many distinct point stabilizers meeting $K$.
3. **Finite presentation and quadratic Dehn function (Theorem III.$\Gamma$.1.1(1)–(2))**: radial geodesic combing toward a basepoint $x_0$ together with $\mathrm{CAT}(0)$ convexity fills loops of length $n$ with $O(n^2)$ triangles of bounded perimeter.
4. **Solvable word and conjugacy problems (Theorem III.$\Gamma$.1.1(3)–(4))**: effective quadratic isoperimetric bound decides the word problem, while semisimplicity plus bounded-width flat-strip comparison bounds the length of minimal conjugators.

## Depends on

- [CAT(0) groups](cat0-group-definition.md)
- [Displacement function and axes of an isometry](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/displacement-and-axes-of-an-isometry.md)
- [Dehn function of a group presentation](../../../../GroupTheory/free-groups/automorphisms-of-free-groups/dehn-functions-of-automorphism-groups-of-free-gr/dehn-function.md)
- [Group given by generators and relations](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)

## Proof depends on

- [Properly discontinuous actions have finite point stabilizers](../../../../Topology/topological-groups/continuous-monoid-and-group-actions/finite-stabilizers-of-properly-discontinuous-actions.md), for item 1 (elliptic implies finite order).
- [Cartan fixed-point theorem in complete CAT(0) spaces](cartan-fixed-point-theorem-cat0.md)
- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](cat-0-comparison-and-metric-convexity.md)
- [Švarc–Milnor as a quasi-isometry](../../actions-and-coarse-geometry/orbit-maps/is-quasi-isometry.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter II.6 (Proposition II.6.10) and Chapter III.$\Gamma$ (Theorem III.$\Gamma$.1.1).
