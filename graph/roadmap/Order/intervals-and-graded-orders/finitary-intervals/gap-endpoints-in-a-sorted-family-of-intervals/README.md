# Gap endpoints in a sorted family of intervals

Order a finite set of $k$ endpoint pairs lexicographically in a linear order. Fix outer endpoints $a,b$. For a gap index from zero through $k$, its first endpoint is $a$ at zero and otherwise the preceding pair's second endpoint; its second endpoint is $b$ at $k$ and otherwise the current pair's first endpoint.

## Idea

These are pairs of endpoints, not a guarantee of positive gap length: overlapping input intervals can give them in reverse order.

## Statements

- [Gap endpoints in a sorted family of intervals (`Finset.intervalGapsWithin`)](gap-endpoints-in-a-sorted-family-of-intervals.md).
