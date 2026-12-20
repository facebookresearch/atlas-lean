# Compact order intervals and the extreme value theorem

Let $X$ and $Y$ be conditionally complete linear orders with their order topologies, with $X$ densely ordered. For $a\le b$ in $X$ and $f:X\to Y$ continuous on $[a,b]$, put $S=f([a,b])$. Then $S=[\inf S,\sup S]$: both extremes are attained, as is every value between them.

## Idea

Compactness supplies the endpoints of the image. Connectedness of the interval rules out a gap between them. These are separate roles: a continuous image of a compact disconnected set can have both extremes and still have gaps.

## Statements

- [The image of a compact order interval includes both extremes (`ContinuousOn.image_Icc`)](the-image-of-a-compact-order-interval-includes-b.md)

## In Mathlib

- [Compactness of every closed bounded order interval as a property of an ordered space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Compact.lean#L51 "CompactIccSpace")
