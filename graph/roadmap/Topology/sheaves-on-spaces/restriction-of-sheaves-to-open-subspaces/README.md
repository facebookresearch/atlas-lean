# Restriction of sheaves to open subspaces

For an open subset $U$ of a topological space $X$ and a category $\mathcal C$, restriction is the functor from $\mathcal C$-valued sheaves on $X$ to $\mathcal C$-valued sheaves on the subspace $U$ that evaluates a sheaf on the images in $X$ of the open subsets of $U$.

## Idea

Opens of $U$ are exactly the opens of $X$ contained in $U$, so a sheaf on $X$ already contains a sheaf on $U$. The slice of the site of $X$ over $U$ gives the same sheaves.

## Statements

- [The restriction functor to an open subspace (`TopologicalSpace.Opens.sheafRestrict`)](the-restriction-functor-to-an-open-subspace.md)
- [Sheaves on the slice site over an open set (`TopologicalSpace.Opens.sheafEquivOver`)](sheaves-on-the-slice-site-over-an-open-set.md): Serves the main statement: it identifies sheaves on the subspace with sheaves on the slice site.
