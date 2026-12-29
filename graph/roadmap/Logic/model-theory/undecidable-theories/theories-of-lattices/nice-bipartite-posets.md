# Nice bipartite posets

A finite partially ordered set $(Q,\le)$ is a *nice bipartite poset* if every element of $Q$ is maximal or minimal and, writing $A$ for the set of maximal elements of $Q$ and $B=Q\setminus A$, the following hold:

1. $|A|\ge 3$ and $|B|\ge 3$;
2. every $a\in A$ lies above two or more elements of $B$, and $a\not\ge b$ for at least one $b\in B$;
3. every $b\in B$ lies below two or more elements of $A$, and $a\not\ge b$ for at least one $a\in A$.

The elements of $B$ are then minimal and not maximal, and those of $A$ are maximal and not minimal, so $A$ and $B$ are also the sets of non-minimal and of minimal elements.

## Depends on

- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Reading $a\in A$ and $b\in B$ as adjacent when $b \lt a$ turns $Q$ into a finite nice bipartite graph with parts $A$ and $B$, in the sense of [The ∃∀-theory of finite nice bipartite graphs is hereditarily undecidable](../theories-of-finite-structures/sigma-2-theory-of-restricted-finite-bipartite.md), and every finite nice bipartite graph arises in this way from exactly one nice bipartite poset up to isomorphism (Remark 2.5, p. 2).

## Sources

- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Section 2, Definitions 2.2, 2.4 and 2.6 and Remark 2.5, p. 2.
