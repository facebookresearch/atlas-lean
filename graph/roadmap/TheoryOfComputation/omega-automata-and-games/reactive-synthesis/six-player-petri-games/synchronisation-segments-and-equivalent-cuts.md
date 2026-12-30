# Maximally repeated strategies, synchronisation segments and synchronisation equivalent cuts

A maximally repeated winning strategy behaves alike after any two partial repetition cuts, the synchronisation segment of a transition is a smallest part of the future of its last known cut that holds every transition not yet following the transition or repeating a loop, and two last known cuts are synchronisation equivalent when their segments are isomorphic.

Let futures, last known cuts and $<$ be as in [Cuts, futures and last known cuts of a branching process](cuts-futures-and-last-known-cuts.md), let $\mathrm{prc}$ and $\mathrm{prc}_{\mathrm{loop}}$ be as in [Partial repetition cuts are imitable](partial-repetition-cuts-are-imitable.md), compare branching processes by the order of [Petri games and winning strategies](petri-games-and-winning-strategies.md), and take isomorphisms of branching processes as in [Cut and glue of branching processes and imitable cuts](cut-and-glue-and-imitable-cuts.md).

- A winning strategy $\sigma$ for a Petri game is *maximally repeated* if $\mathrm{Fut}(\sigma, \mathrm{lkc}(t_1))$ and $\mathrm{Fut}(\sigma, \mathrm{lkc}(t_2))$ are isomorphic for all transitions $t_1, t_2$ of $\sigma$ with $\mathrm{prc}(t_1, t_2)$.
- For a branching process $B$ and a transition $t$ of $B$, a *synchronisation segment* $\mathrm{Seg}(t)$ is a smallest branching process with $\mathrm{Seg}(t) \le \mathrm{Fut}(B, \mathrm{lkc}(t))$ such that every transition $t'$ of $\mathrm{Fut}(B, \mathrm{lkc}(t))$ that is not a transition of $\mathrm{Seg}(t)$ satisfies (a) $t \le p$ for every place $p \in \mathit{pre}(t')$, or (b) $\mathrm{prc}_{\mathrm{loop}}(t_1, t_2)$, $t_3 \le t_2$ and $\mathrm{prc}(t', t_3)$ for some transitions $t_1, t_2, t_3$ of $\mathrm{Seg}(t)$.
- For a maximally repeated winning strategy $\sigma$ and transitions $t_1, t_2$ of $\sigma$, $\mathrm{lkc}(t_1)$ and $\mathrm{lkc}(t_2)$ are *synchronisation equivalent cuts*, written $\mathrm{sqc}(t_1, t_2)$, if $\mathrm{Seg}(t_1)$ and $\mathrm{Seg}(t_2)$ are isomorphic. They form an *s-loop*, written $\mathrm{sqc}_{\mathrm{loop}}(t_1, t_2)$, if moreover $t_1 < t_2$.

## Remarks

The source's claims beyond the statement above. Every winning strategy $\sigma$ yields a maximally repeated winning strategy, a *maximally repeated strategy of* $\sigma$ (§3, p. 122).

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [Cuts, futures and last known cuts of a branching process](cuts-futures-and-last-known-cuts.md)
- [Partial repetition cuts are imitable](partial-repetition-cuts-are-imitable.md)
- [Cut and glue of branching processes and imitable cuts](cut-and-glue-and-imitable-cuts.md)

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: maximally repeated strategies (§3, p. 122); Definitions 3.3 and 3.4, with Figures 6 and 7 (§3, pp. 123–124). The source writes the condition of a maximally repeated strategy with the futures of the transitions $t_1$ and $t_2$; futures are defined for cuts, and the futures of $\mathrm{lkc}(t_1)$ and $\mathrm{lkc}(t_2)$ are taken here. <https://arxiv.org/abs/2310.01000v1>
