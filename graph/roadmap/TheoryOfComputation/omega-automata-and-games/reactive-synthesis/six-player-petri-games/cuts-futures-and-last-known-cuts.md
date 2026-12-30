# Cuts, futures and last known cuts of a branching process

A cut of a branching process is one of its reachable markings, the future of a cut is the part of the process that lies after or beside it, and a transition's last known cut is the set of places that are initially marked or produced by one of its causal predecessors, and consumed by none of them.

Let $N_0$ be a safe net and $B = (N, \pi)$ one of its [branching processes](petri-games-and-winning-strategies.md), where $N = (\mathcal P_B, \mathcal T_B, \mathit{pre}_B, \mathit{post}_B, \mathit{In}_B)$, with causality $\le$ and concurrency as defined there. Write $x < y$ when $x \le y$ and $x \ne y$, and $x \parallel y$ when $x$ and $y$ are concurrent.

- A *cut* of $B$ is a reachable marking of $N$.
- For a cut $C$, the *future* $\mathrm{Fut}(B, C)$ is the net whose places and transitions are the nodes $x$ of $N$ with $p \le x$ or $p \parallel x$ for every $p \in C$, whose preset and postset maps are those of $N$ restricted to these transitions, and whose initial marking is $C$; it carries the restriction of $\pi$.
- For a transition $t \in \mathcal T_B$, the *last known cut* $\mathrm{lkc}(t)$ is the set of places $p \in \mathcal P_B$ with $p \nless t$ such that $t' \le t$ for every $t' \in \mathit{pre}_B(p)$, and the *last known marking* of $t$ is the marking $\mathrm{lkm}(t) = \pi(\mathrm{lkc}(t))$ of $N_0$.

## Remarks

The source's claims beyond the statement above. The cuts of $B$ are its maximal sets of pairwise concurrent places (§3, p. 121, citing B. Finkbeiner and P. Gölz, *Synthesis in distributed environments*, FSTTCS 2017, LIPIcs 93, paper 28 (not read; unverified)), for each transition, its last known cut is the cut reached by firing all of its causal predecessors, and $\mathrm{Fut}(B, C)$, with the restriction of $\pi$, forms a branching process of $N_0$ with its initial marking replaced by $\pi(C)$ (§3, p. 121).

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: the standing assumption that all Petri nets are safe (§2, p. 116); cuts, futures of cuts, last known cuts and last known markings (§3, p. 121). <https://arxiv.org/abs/2310.01000v1>
