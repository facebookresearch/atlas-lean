# Stalks and points of a topological site

Let $\mathcal C$ be a category with colimits, $F$ a $\mathcal C$-valued presheaf on a topological space $X$ and $x$ a point of $X$. The stalk $F_x$ is the colimit of the values $F(U)$ over the open neighbourhoods $U$ of $x$, along the restriction maps.

## Idea

The stalk keeps only what a section looks like arbitrarily close to $x$. Each point of $X$ is also a point of the site of open sets in the sense of topos theory, and these points detect everything.

For a presheaf of sets, two sections over neighbourhoods of $x$ have the same germ at $x$ exactly when they agree on some smaller neighbourhood of $x$. The germ of a continuous function can contain more information than its value at $x$: on the real line the identity and the zero function agree at zero but have different germs there. A morphism of sheaves of sets is an isomorphism exactly when the map it induces on every stalk is bijective.

## Statements

- [The stalk of a presheaf at a point (`TopCat.Presheaf.stalk`)](the-stalk-of-a-presheaf-at-a-point.md)
- [The point of the site attached to a point of the space (`Opens.pointGrothendieckTopology`)](the-point-of-the-site-attached-to-a-point-of-the.md): Serves the main statement: it is the topos-theoretic point whose fibres compute stalks.

## In Mathlib

- [The germ map from sections over an open neighbourhood to the stalk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Stalks.lean#L91 "TopCat.Presheaf.germ")
- [A morphism of sheaves is an isomorphism exactly when all its stalk maps are, for values in a concrete category with limits and colimits whose forgetful functor reflects isomorphisms and preserves limits and filtered colimits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Stalks.lean#L671 "TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso")

## Sources

- The Stacks Project, Section 6.16, <https://stacks.math.columbia.edu/tag/007S>: Lemma 6.16.1, for sheaves of sets.
