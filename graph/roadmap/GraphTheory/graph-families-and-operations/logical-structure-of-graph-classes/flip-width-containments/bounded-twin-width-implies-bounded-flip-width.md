# Bounded twin-width implies bounded flip-width

For every twin-width bound $d$ and every finite radius $r\ge 0$ there is a width $k(r,d)$ such that every finite simple graph $G$ of twin-width at most $d$ satisfies $\mathrm{fw}_r(G)\le k(r,d)$. In particular, every class of bounded twin-width has bounded flip-width.

## Proof idea

The flipper follows an uncontraction sequence of red degree at most $d$. After the round for a partition, all positions reachable on the runner's *next* move lie in the parts within red distance $r$ of the runner's current part. At the singleton partition every ball of radius $r$ in the red graph comprises a single vertex of $G$, so the runner is trapped (§7, sketch after Theorem 7.1).

## Remarks

The source's claims beyond the statement above. "Therefore, bounded twin-width implies bounded flip-width, but the converse does not hold: the class of subcubic graphs has bounded expansion, and hence bounded flip-width, but does not have bounded twin-width [BGK+21]." (Toruńczyk, arXiv:2302.00352v3, §7, paragraph after the proof sketch of Theorem 7.1.) "By the results above, classes of bounded flip-width include all classes with bounded expansion as well as classes of bounded twin-width. As those two notions are incomparable, classes of bounded flip-width strictly extend each of them." (§2, paragraph after Theorem 2.7.)

## Depends on

- [Twin-width via red graphs](twin-width.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Shatter function of a graph](graph-shatter-function.md)
- [Red balls across one split](twin-width-red-balls-across-split.md)
- [Neighborhood types around red balls](twin-width-neighborhood-types.md)
- [Size of the flipper partition](twin-width-flipper-partition-size.md)
- [Partition flips of a graph](../flip-width-partition-flips.md)
- [Preservation of the runner's red-ball invariant](twin-width-runner-red-ball-invariant.md)
- [Flip-width bound in terms of the shatter function](twin-width-flip-width-shatter-bound.md)
- [Power-set bound for the shatter function](graph-shatter-function-powerset-bound.md)
- [Flip-width of bounded twin-width classes](bounded-twin-width-class-flip-width.md)

## Expansion

1. Reconcile the statement's empty-graph quantifier with the nonempty-graph definition of [twin-width](twin-width.md).
2. Justify the original small-parameter formulation at $r=0$ and $d\le 1$, including the meaning of $d^{O(r)}$ there.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorems 2.7 and 7.1, Appendix G.1, and the subcubic counterexample immediately after Theorem 7.1 (citing Bonnet et al., *Twin-width II: small classes*). For the expansion comparison see Theorem 2.5(3) and Example 3.2.
