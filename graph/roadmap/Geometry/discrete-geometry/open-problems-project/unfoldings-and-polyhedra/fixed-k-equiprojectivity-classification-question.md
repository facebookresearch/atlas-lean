# Classifying equiprojective polyhedra with a fixed number of sides

**Question as posed (TOPP 76).** For a given integer $k\ge3$, classify or construct all $k$-equiprojective convex polyhedra. The common side count refers to orthogonal projections in directions not parallel to any facet plane.

The [compensating-pair characterization](equiprojectivity-criterion-proof/equiprojectivity-by-compensating-pairs-theorem.md) decides whether a given polyhedron is equiprojective. The original question asks for all polyhedra at the prescribed count rather than just recognition of equiprojectivity. For example, the [cube gives a six-sided case](six-sided-generic-projections-of-a-cube.md).

## Known constructions

- [Prisms](prism-shadow-side-count.md): an $n$-gonal prism gives $n+2$ sides, so this family realizes every integer $k\ge 5$.
- [Three-dimensional zonotopes](zonotope-projections/zonotope-equiprojectivity.md): a zonotope with $r$ distinct generator directions gives $2r$ sides.

Neither construction claims to exhaust the polytopes at a fixed side count.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](k-equiprojective-convex-polyhedra.md).

## Proof depends on

The classification question does not assume an answer.

## Expansion

Separate families for which the prescribed side count can be derived from a construction from any assertion that those families exhaust the possibilities for a given $k$. A criterion for testing an input polyhedron is not an exhaustiveness theorem.

## Sources

- [The Open Problems Project, problem 76](https://topp.openproblem.net/p76) (question and examples).
- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; the authors' CCCG 2003 version, §1, distinguishes recognition from generating the whole class.
