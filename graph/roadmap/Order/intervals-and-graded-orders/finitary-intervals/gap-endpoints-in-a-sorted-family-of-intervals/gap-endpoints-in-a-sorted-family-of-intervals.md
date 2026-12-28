# Gap endpoints in a sorted family of intervals

Order a finite set of $k$ endpoint pairs lexicographically in a linear order. Fix outer endpoints $a,b$. For a gap index from zero through $k$, its first endpoint is $a$ at zero and otherwise the preceding pair's second endpoint; its second endpoint is $b$ at $k$ and otherwise the current pair's first endpoint.

## Sources

- Mathlib, [`Finset.intervalGapsWithin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Finset/Gaps.lean#L62 "Finset.intervalGapsWithin").
