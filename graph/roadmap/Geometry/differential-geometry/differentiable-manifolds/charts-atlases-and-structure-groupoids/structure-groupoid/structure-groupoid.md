# Axioms for admissible coordinate changes

Let $H$ be a topological space. A structure groupoid on $H$ is a set $G$ of open partial homeomorphisms from $H$ to $H$ (homeomorphisms from an open subset of $H$ onto an open subset of $H$) such that:

1. if $e,e'\in G$, then the composite $e'\circ e$ belongs to $G$; it is the open partial homeomorphism with domain $\{y\in\operatorname{source}(e):e(y)\in\operatorname{source}(e')\}$;
2. if $e\in G$, then its inverse $e^{-1}$, from $\operatorname{target}(e)$ onto $\operatorname{source}(e)$, belongs to $G$;
3. the identity of $H$, with domain and image all of $H$, belongs to $G$;
4. (locality) if $e$ is an open partial homeomorphism of $H$ such that every $y\in\operatorname{source}(e)$ has an open neighbourhood $U$ for which the restriction of $e$ to $\operatorname{source}(e)\cap U$ belongs to $G$, then $e\in G$;
5. if $e\in G$ and $e'$ is an open partial homeomorphism of $H$ with the same domain as $e$ and agreeing with $e$ on it, then $e'\in G$.

## Sources

- Mathlib, [`StructureGroupoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/StructureGroupoid.lean#L90 "StructureGroupoid").
