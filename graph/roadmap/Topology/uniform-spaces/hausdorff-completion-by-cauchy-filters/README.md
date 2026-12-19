# Hausdorff completion by Cauchy filters

Let $X$ be a uniform space. Give its space of Cauchy filters the uniformity generated, for each entourage $U$ of $X$, by the set of pairs $(F,G)$ for which $U\in F\times G$. Here $F\times G$ is the product filter: membership means that $U$ contains some rectangle $A\times B$ with $A\in F$ and $B\in G$. The Hausdorff completion of $X$ is the quotient of this space identifying $F$ and $G$ exactly when every entourage of $X$ belongs to $F\times G$.

## Idea

Two ways of approaching a missing point should not supply two new points. The final quotient removes precisely the distinctions invisible to neighbourhoods.

## Statements

- [The separated space of Cauchy filters (`UniformSpace.Completion`)](the-separated-space-of-cauchy-filters.md)
