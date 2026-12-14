# Passing to induced subgraphs

Let $\mathcal C$ be a flip-breakable graph class. Its hereditary closure, consisting of the induced subgraphs of graphs in $\mathcal C$ up to isomorphism, is flip-breakable with the same bounds $k_r$ and $N_r$ at each radius $r$.

## Proof

Let $G\in\mathcal C$, let $U\subseteq V(G)$, and take $W\subseteq U$ with $|W|\ge N_r(m)$. Apply flip-breakability in $G$ to this very set $W$, obtaining $A,B\subseteq W$ and a flip $H$. Intersect each part of the partition with $U$ and discard empty parts. Keeping the flip choices for the surviving parts gives $H[U]$ as a $k_r$-flip of $G[U]$. Every path in $H[U]$ is also a path in $H$, so there is still no path of length at most $r$ from $A$ to $B$.

## Depends on

- [Flip-breakability at every radius](flip-breakability.md)

## Proof depends on

- [Flips on a bounded vertex partition](k-flips.md)

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739); [full version](https://arxiv.org/abs/2403.15201v2), Definition 1.2, Section 4 on induced subgraphs and flips, and the hereditary-closure step in the proof of Lemma 19.6, specialized to graphs.
