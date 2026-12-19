# Flip-width does not increase on induced subgraphs

Let $H$ be an induced subgraph of a finite simple graph $G$. For every radius $r\in\mathbb N\cup\{\infty\}$, with $0\in\mathbb N$,

$$
\mathrm{fw}_r(H)\le\mathrm{fw}_r(G).
$$

Consequently, a graph class has bounded flip-width if and only if its hereditary closure, the class of all induced subgraphs of its members, has bounded flip-width.

## Proof

Play a winning strategy on $G$ using the runner's positions in $H$. Whenever the strategy announces a $k$-flip $G_i$, announce its restriction to $V(H)$. This is a $k$-flip of $H$: intersect the parts with $V(H)$, discard empty parts, and flip the same pairs of surviving parts. Because $H$ is induced, the initial graph is also the restriction of $G$. Each path the runner takes in the restricted previous graph is therefore legal in the simulated game on $G$. An endpoint isolated in $G_i$ is isolated in its restriction, so the strategy wins on $H$ as well.

## Depends on

- [Flip-width](flip-width.md)

## Proof depends on

- [Flips on a bounded vertex partition](flip-breakability-dependence/k-flips.md)

## Sources

- S. Toruńczyk, [“Flip-width: Cops and Robber on dense graphs”](https://doi.org/10.1109/FOCS57990.2023.00045), FOCS 2023. [Full version, arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), §3.1 (hereditary closure) and §5, Lemma 5.7; see also §2, “Flip-width.”
