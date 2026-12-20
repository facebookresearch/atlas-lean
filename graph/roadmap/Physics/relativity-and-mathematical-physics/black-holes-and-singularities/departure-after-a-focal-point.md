# Departure from the future boundary after a focal point

The issue for the [Penrose theorem](penrose-singularity-theorem.md) is how far a
null normal may contribute to the boundary of the causal future of the trapped
surface $S$. Work in the globally hyperbolic setting of that argument. Consider a
future null geodesic $\gamma:[0,b]\to M$ starting orthogonally from $S$, with a
focal point to $S$ at affine parameter $a$, where $0<a<b$.

## Depends on

- [Global hyperbolicity in the causal hierarchy](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)
- [Null normals and focal points in codimension two](null-normal-geometry.md)
- [Geodesic velocity curves](../lorentzian-geometry-and-causal-structure/is-geodesic-velocity-curve-on.md)
- [Chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)

## Proof depends on

- [Smooth variations of null normals](smooth-null-normal-variation.md)

## Expansion

The goal is to exclude $\gamma(b)$ from $\partial J^+(S)$, not to exclude
$\gamma(a)$. Develop the variation with starting point free on $S$ and smooth
future null normal initial velocities. Isolate the deformation step: construct a
timelike curve from $S$ to $\gamma(t)$ for some $a<t\le b$. Check the push-up
argument along the remaining segment when $t<b$, then use openness of the
chronological future. A source for the deformation step must cover focal points
to a submanifold, not just conjugate points to a fixed event.

## Sources

- Initial data: ATLAS, `Lorentzian.Spacetime.IsNormalAt` and `IsFutureNull`; the separate variation problem specifies the required neighbourhood conditions.
- Causal steps to apply after deformation: ATLAS, [chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md), properties 1–2.
- Background to the Penrose argument: E. Witten, *Light rays, singularities, and all that*, Reviews of Modern Physics 92 (2020), 045004, arXiv:1901.03928v6, §§5.4–5.6 (not read; unverified).
