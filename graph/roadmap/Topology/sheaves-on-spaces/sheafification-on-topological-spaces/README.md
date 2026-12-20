# Sheafification on topological spaces

For a presheaf of types $F$ on a topological space $X$, its sheafification is the sheaf whose sections over an open $U$ are the functions $f$ assigning to each $x\in U$ an element of the stalk $F_x$ such that every point of $U$ has an open neighbourhood $V$ in $U$ and a section $g$ of $F$ over $V$ with $f(y)$ the germ of $g$ at $y$ for all $y\in V$.

## Idea

Keep only what is visible locally: a section of the sheafification is a choice of germs that locally comes from actual sections. Stalks do not change.

## Statements

- [The sheafification of a presheaf of types (`TopCat.Presheaf.sheafify`)](the-sheafification-of-a-presheaf-of-types.md)
- [Sheafification keeps the stalks (`TopCat.Presheaf.sheafifyStalkIso`)](sheafification-keeps-the-stalks.md): Serves the main definition: it shows that sheafification changes no stalk.
