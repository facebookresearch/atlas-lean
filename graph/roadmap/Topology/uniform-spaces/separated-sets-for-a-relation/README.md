# Separated sets for a relation

Let $R\subseteq X\times X$ be a relation on a set $X$. A subset $S\subseteq X$ is $R$-separated if $(x,y)\notin R$ for every ordered pair of distinct points $x,y\in S$.

## Idea

For a positive radius in a metric space, let two points be related when their distance is at most that radius. Distinct centres of a separated set are farther apart than the radius. If the centres form a maximal separated subset of a region, every point in the region lies within the radius of some centre; otherwise it could be added.

## Statements

- [Pairwise exclusion of related points (`SetRel.IsSeparated`)](pairwise-exclusion-of-related-points.md)
