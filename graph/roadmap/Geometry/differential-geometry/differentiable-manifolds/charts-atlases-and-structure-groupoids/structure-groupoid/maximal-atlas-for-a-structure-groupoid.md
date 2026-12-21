# Maximal atlas for a structure groupoid

Let $H$ and $M$ be topological spaces, with $M$ a charted space modelled on $H$, and let $G$ be a structure groupoid on $H$. The maximal atlas of $M$ for $G$ is the set of all open partial homeomorphisms $e$ from $M$ to $H$ such that, for every chart $e'$ in the atlas of $M$, both transition maps $e'\circ e^{-1}$ and $e\circ e'^{-1}$ belong to $G$. These transition maps are open partial homeomorphisms of $H$, each defined where the composite makes sense.

The definition does not assume that $M$ has groupoid $G$.

## Sources

- Mathlib, [`StructureGroupoid.maximalAtlas`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/HasGroupoid.lean#L93 "StructureGroupoid.maximalAtlas").
