# Sheafed spaces

Fix a category $C$. A $C$-valued sheafed space consists of a topological space $X$ and a contravariant functor $F$ from its open sets, ordered by inclusion, to $C$, satisfying the sheaf condition. For every object $A$ of $C$ and every open cover $(U_i)$ of an open set $U$, maps $A\to F(U_i)$ agreeing after restriction to each overlap come from exactly one map $A\to F(U)$. This includes the empty cover of the empty set.

## Idea

The sheaf condition controls gluing, not what the local data are made of. The category of values can therefore be kept separate from the topology.

## Statements

- [A space with a sheaf](sheafed-space.md)
- [Forgetting the sheaf condition is fully faithful](forgetting-the-sheaf-condition.md)
- [Restriction along an open embedding](restriction-along-an-open-embedding.md)
- [Global sections as a functor](global-sections.md)
