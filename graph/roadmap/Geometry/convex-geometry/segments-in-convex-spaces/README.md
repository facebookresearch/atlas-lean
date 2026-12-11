# Segments in convex spaces

In a convex space $X$ over a strictly ordered semiring $R$, the closed segment from $x$ to $y$ consists of their two-point convex combinations. The weights on $x$ and $y$ range over all nonnegative scalars with sum one.

## Idea

Keep the two endpoints fixed and vary their weights. Each allowed choice picks a point on the closed segment.

Source: Mathlib, [`Convexity.Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Segment.lean#L38 "Convexity.Icc").

## Statements

- [The closed segment between two points](closed-segment.md)
- [The open segment between two points](open-segment.md)
- [The half-open segment from a first point to a second](half-open-segment.md)
- [Adjoining the second endpoint gives the closed segment](adjoin-the-second-endpoint.md)
- [An open segment with coincident endpoints](open-segment-at-one-point.md)
