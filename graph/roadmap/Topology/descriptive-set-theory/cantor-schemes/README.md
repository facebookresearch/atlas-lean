# Cantor schemes

Let $A$ assign a subset $A(l)$ of a type $\alpha$ to every finite list $l$ of elements of $\beta$. For an infinite sequence $x=(x_0,x_1,\ldots)$ in $\beta$ and $n\ge 0$, let $r_n(x)$ be the list of its first $n$ entries, newest first: $r_n(x)=[x_{n-1},\ldots,x_1,x_0]$, the empty list for $n=0$. The map induced by $A$ is defined on the sequences $x$ for which the sets $A(r_n(x))$, $n\ge 0$, have a common point, and sends such an $x$ to a chosen common point.

## Idea

A scheme describes a point by successive approximations, one set per finite initial segment. Disjointness makes the induced map injective and shrinking diameters make it continuous.

## Statements

- [The map induced by a scheme (`CantorScheme.inducedMap`)](the-map-induced-by-a-scheme.md)
- [Schemes with shrinking nested pieces are defined everywhere (`CantorScheme.ClosureAntitone.map_of_vanishingDiam`)](schemes-with-shrinking-nested-pieces-are-defined.md): Serves the main definition: it gives conditions under which the induced map is total.
