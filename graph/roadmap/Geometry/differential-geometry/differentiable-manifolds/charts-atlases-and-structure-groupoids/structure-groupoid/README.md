# Structure groupoid

A structure groupoid on a topological space $H$ is a set $G$ of open partial homeomorphisms of $H$ (homeomorphisms between open subsets of $H$) that contains the identity of $H$ and is closed under composition and inverses. It is also local: an open partial homeomorphism whose restriction to an open neighbourhood of each point of its domain lies in $G$ itself lies in $G$. Finally, membership depends only on the domain and the values there.

## Idea

The groupoid says which changes of coordinates are allowed. Taking all open partial homeomorphisms gives topological manifolds. Taking the $C^n$ diffeomorphisms between open subsets of a model space gives $C^n$ manifolds; holomorphic maps give complex manifolds. A charted space whose transition maps all lie in $G$ is said to have groupoid $G$. Its maximal atlas collects every chart compatible with the given atlas, so two atlases with the same maximal atlas define the same structure.

Structomorphisms are the isomorphisms of the theory: homeomorphisms that look like elements of $G$ when read in charts. For the $C^\infty$ groupoid they are diffeomorphisms. More generally, a property of maps between open pieces of model spaces can be lifted to charted spaces by testing it in the preferred charts. For a property invariant under the groupoid, the answer then does not depend on the charts used. This is the pattern behind smoothness of maps between manifolds.

## Statements

- [Axioms for admissible coordinate changes](structure-groupoid.md) — the definition.
- [Charted space with transition maps in a groupoid](transition-maps-in-a-structure-groupoid.md) — what it means for a charted space to carry the structure.
- [Maximal atlas for a structure groupoid](maximal-atlas-for-a-structure-groupoid.md) — all charts compatible with the atlas.
- [Structomorphism between charted spaces](structomorphism-between-charted-spaces.md) — the isomorphisms for a groupoid.
- [Property lifted through the preferred charts](property-lifted-through-preferred-charts.md) — not itself about groupoids: how properties in the model become properties of maps between charted spaces; for properties invariant under the groupoid, the result does not depend on the charts.

## Sources

- Mathlib, [`StructureGroupoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/StructureGroupoid.lean#L90 "StructureGroupoid").
- Mathlib, [`HasGroupoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/HasGroupoid.lean#L34 "HasGroupoid").
