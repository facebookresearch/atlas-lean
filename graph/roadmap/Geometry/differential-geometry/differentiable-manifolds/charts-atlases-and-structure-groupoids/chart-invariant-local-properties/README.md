# Chart-invariant local properties

Let $G$ and $G'$ be structure groupoids on topological spaces $H$ and $H'$. Write $P(f,S,x)$ for a predicate on a function $f:H\to H'$, a subset $S\subseteq H$ and a point $x\in H$; membership $x\in S$ is not assumed. The predicate is locally invariant for this pair of groupoids if all four conditions hold:

1. For every open neighbourhood $U$ of $x$, $P(f,S,x)$ is equivalent to $P(f,S\cap U,x)$.
2. If $e\in G$, $x\in\operatorname{dom}(e)$ and $P(f,S,x)$ holds, then $P(f\circ e^{-1},\{z:e^{-1}(z)\in S\},e(x))$ holds.
3. If $f$ and $g$ agree on $S$ and at $x$, then $P(f,S,x)$ implies $P(g,S,x)$.
4. If $d\in G'$, $f(S)\subseteq\operatorname{dom}(d)$, $f(x)\in\operatorname{dom}(d)$ and $P(f,S,x)$ holds, then $P(d\circ f,S,x)$ holds.

In the second condition the set is the preimage of $S$ under the inverse function of the partial homeomorphism, using its total representative.

## Idea

The source chart changes the set and the base point as well as the function. A target chart changes the values of the function.

## Statements

- [Locality and invariance under two structure groupoids](locality-and-invariance-under-two-structure-grou.md)
- [Testing a lifted property in chosen compatible charts](testing-a-lifted-property-in-chosen-compatible-c.md)

## Background

- [Structure groupoid](../structure-groupoid/README.md)

## Sources

- Mathlib, [`StructureGroupoid.LocalInvariantProp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/LocalInvariantProperties.lean#L67 "StructureGroupoid.LocalInvariantProp").
