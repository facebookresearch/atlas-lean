# Stalks and points of a topological site

Let $\mathcal C$ be a category with colimits, $F$ a $\mathcal C$-valued presheaf on a topological space $X$ and $x$ a point of $X$. The stalk $F_x$ is the colimit of the values $F(U)$ over the open neighbourhoods $U$ of $x$, along the restriction maps.

## Idea

The stalk keeps only what a section looks like arbitrarily close to $x$. Each point of $X$ is also a point of the site of open sets in the sense of topos theory, and these points detect everything.

## Statements

- [The stalk of a presheaf at a point (`TopCat.Presheaf.stalk`)](the-stalk-of-a-presheaf-at-a-point.md)
- [The point of the site attached to a point of the space (`Opens.pointGrothendieckTopology`)](the-point-of-the-site-attached-to-a-point-of-the.md): Serves the main statement: it is the topos-theoretic point whose fibres compute stalks.

## In Mathlib

- [The germ map from sections over an open neighbourhood to the stalk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Stalks.lean#L91 "TopCat.Presheaf.germ")
