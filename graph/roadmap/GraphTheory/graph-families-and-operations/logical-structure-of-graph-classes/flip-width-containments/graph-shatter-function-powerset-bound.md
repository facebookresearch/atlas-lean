# Power-set bound for the shatter function

For every [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md) $G$ and every integer $n\ge 0$, the [shatter function](graph-shatter-function.md) satisfies

$$
\pi_G(n)\le 2^n.
$$

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Shatter function of a graph](graph-shatter-function.md)

## Proof depends on

- A finite set with $m$ elements has $2^m$ subsets (Mathlib, `Finset.card_powerset`).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, §7, definition of the shatter function immediately preceding Theorem 7.1.
- Mathlib, `Finset.card_powerset` in `Mathlib/Data/Finset/Powerset.lean`, at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: the power set of a finite set with $m$ elements has $2^m$ elements.
