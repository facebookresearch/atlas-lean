# Krull dimension of topological spaces

The Krull dimension of a topological space is the supremum of the lengths of finite strictly increasing chains of nonempty irreducible closed subsets. A chain with $n+1$ terms has length $n$. Unbounded lengths give infinity; if there is no such subset, the dimension is the bottom value, below zero. A nonempty closed set is irreducible if it is not a union of two proper closed subsets of itself.

## Idea

In an irreducible space the whole space can be the last term. A bound of one then leaves room for at most one smaller irreducible closed set along any given chain, strongly limiting the possible point closures. The [dimension bound for a proper closed subset of an irreducible set](../topological-krull-dim-add-one-le-of-is-c.md) makes this extra step in a chain explicit.

## Statements

- [Krull dimension from chains of irreducible closed sets (`topologicalKrullDim`)](lengths-of-irreducible-closed-chains.md)
- [Proper closed subsets of a noetherian irreducible T0 space of dimension at most one are finite](finite-of-is-closed-of-ne-univ-of-topolo.md) — Uses the dimension-one bound and noetherianity to control all proper closed subsets.
- [Points of an irreducible space of dimension at most one](is-closed-singleton-or-is-generic-point.md) — Applies the chain bound to closures of individual points in an irreducible space.
- [Points of a quasi-sober irreducible space of dimension at most one](is-closed-singleton-or-eq-generic-point.md) — Specializes the point-closure description to the quasi-sober case, where a generic point is available.
