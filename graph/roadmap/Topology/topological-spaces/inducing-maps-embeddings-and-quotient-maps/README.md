# Inducing maps, embeddings and quotient maps

Let $q:X\to Y$ be a surjection between topological spaces such that a subset of $Y$ is open exactly when its inverse image under $q$ is open. For any map $g:Y\to Z$ to a topological space, $g$ is continuous if and only if $g\circ q$ is continuous.

## Idea

To define a continuous map on a space of equivalence classes, first give a continuous map upstairs that is constant on classes. The quotient topology is exactly what allows the resulting map downstairs to inherit continuity.

## Statements

- [A function on the target of a quotient map is continuous iff its composite with the quotient map is continuous (`Topology.IsQuotientMap.continuous_iff`)](quotient-map-universal-property.md)
- [A continuous surjective open map is a quotient map](open-continuous-surjection-quotient-map.md) — Gives a practical sufficient condition for the surjection used in the continuity test.
- [The restriction of a quotient map $q\colon X \to Y$ of topological spaces to an open (or closed) saturated subset $U$ is a quotient map $U \to q(U)$](quotient-map-restriction-open-saturated.md) — Identifies restrictions to saturated subsets that are still quotient maps, so the same test applies there.
