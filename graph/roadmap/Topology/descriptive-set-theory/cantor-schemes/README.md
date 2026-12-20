# Cantor schemes

Let $A$ assign a subset $A(l)$ of a type $\alpha$ to every finite sequence $l$ of elements of $\beta$. The map induced by $A$ is defined on the infinite sequences $x$ in $\beta$ for which the sets $A(l)$, over the finite initial segments $l$ of $x$, have a common point, and sends such an $x$ to a chosen common point.

## Idea

A scheme describes a point by successive approximations, one set per finite initial segment. Disjointness makes the induced map injective and shrinking diameters make it continuous.

## Statements

- [The map induced by a scheme (`CantorScheme.inducedMap`)](the-map-induced-by-a-scheme.md)
- [Schemes with shrinking closed pieces are defined everywhere (`CantorScheme.ClosureAntitone.map_of_vanishingDiam`)](schemes-with-shrinking-closed-pieces-are-defined.md): Serves the main definition: it gives conditions under which the induced map is total.
