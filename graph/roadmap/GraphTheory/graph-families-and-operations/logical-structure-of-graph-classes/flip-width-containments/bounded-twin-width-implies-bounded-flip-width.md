# Bounded twin-width implies bounded flip-width

For every twin-width bound $d$ and every finite radius $r\ge 0$ there is a width $k(r,d)$ such that every finite simple graph $G$ of twin-width at most $d$ satisfies $\mathrm{fw}_r(G)\le k(r,d)$. In particular, every class of bounded twin-width has bounded flip-width.

## Proof idea

The flipper follows an uncontraction sequence of red degree at most $d$. After the round for a partition, all positions reachable on the runner's *next* move lie in the parts within red distance $r$ of the runner's current part. At the singleton partition every ball of radius $r$ in the red graph comprises a single vertex of $G$, so the runner is trapped (§7, sketch after Theorem 7.1).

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

## Expansion

- Prove that a graph of twin-width at most $d\le1$ has twin-width at most $2$ (not covered in Toruńczyk, 2024, arXiv:2302.00352v3, Theorem 7.1).
- Prove that $\mathrm{fw}_0(G)\le 3$ for every graph $G$ (not covered in Toruńczyk, 2024, arXiv:2302.00352v3, Theorem 7.1).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorems 2.7 and 7.1, Appendix G.1, and the subcubic counterexample immediately after Theorem 7.1 (citing Bonnet et al., *Twin-width II: small classes*). For the expansion comparison see Theorem 2.5(3) and Example 3.2.
- Toruńczyk, arXiv:2302.00352v3 (2024), read; published as the work cited above.
