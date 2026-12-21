# Presheaves on a topological space

For a category $\mathcal C$ and a topological space $X$, a $\mathcal C$-valued presheaf on $X$ is a contravariant functor from the open sets of $X$, ordered by inclusion, to $\mathcal C$: an object $F(U)$ for each open $U$ and a restriction morphism $F(V)\to F(U)$ whenever $U\subseteq V$, compatible with composition. Presheaves form the functor category.

## Idea

A presheaf records data attached to open sets together with a way to restrict it to smaller opens, without yet asking that local data glue.

## Statements

- [Presheaves on a space (`TopCat.Presheaf`)](presheaves-on-a-space.md)
- [Pushing a presheaf forward along a continuous map (`TopCat.Presheaf.pushforward`)](pushing-a-presheaf-forward-along-a-continuous-ma.md): Serves the main definition: it moves presheaves between spaces.
