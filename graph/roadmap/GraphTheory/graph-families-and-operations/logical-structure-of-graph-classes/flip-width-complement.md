# Flip-width is invariant under complementation

For every finite simple graph $G$ and every radius $r\in\mathbb N\cup\{\infty\}$, with $0\in\mathbb N$, the complement $\overline G$ satisfies

$$
\mathrm{fw}_r(\overline G)=\mathrm{fw}_r(G).
$$

## Proof

Fix a partition of the vertex set. To obtain the same graph starting from $\overline G$ instead of $G$, flip exactly the part pairs that were not flipped before, including pairs of a part with itself. Thus $G$ and $\overline G$ admit exactly the same $k$-flips.

Only the initial graph for the runner's first move differs. In the game on $\overline G$, the flipper can first announce $G$ itself, a $1$-flip of $\overline G$. Unless already trapped, the runner is now at a vertex from which a winning strategy on $G$ can start, with $G$ as the previous graph. This gives $\mathrm{fw}_r(\overline G)\le\mathrm{fw}_r(G)$; interchanging the two graphs gives the reverse inequality.

## Depends on

- [Flip-width](flip-width.md)

## Proof depends on

- [Flips on a bounded vertex partition](flip-breakability-dependence/k-flips.md)

## Sources

- S. Toruńczyk, [“Flip-width: Cops and Robber on dense graphs”](https://doi.org/10.1109/FOCS57990.2023.00045), FOCS 2023. [Full version, arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), §5.1, Example 5.8; the order of moves is specified just before Definition 5.2.
