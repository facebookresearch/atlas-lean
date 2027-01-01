# Partial repetition cuts are imitable

In a winning strategy for a Petri game in which every transition produces at least one place, if two transitions have the same last known marking and their last known cuts differ only in the places the two transitions produce, then either last known cut can take over the future of the other.

For transitions $t_1, t_2$ of a [branching process](petri-games-and-winning-strategies.md), with $\mathrm{lkc}$, $\mathrm{lkm}$ and $<$ as in [Cuts, futures and last known cuts of a branching process](cuts-futures-and-last-known-cuts.md), $\mathrm{lkc}(t_1)$ and $\mathrm{lkc}(t_2)$ are *partial repetition cuts*, written $\mathrm{prc}(t_1, t_2)$, if $\mathrm{lkm}(t_1) = \mathrm{lkm}(t_2)$ and $\mathrm{lkc}(t_1) \setminus \mathit{post}(t_1) = \mathrm{lkc}(t_2) \setminus \mathit{post}(t_2)$. They form a *loop*, written $\mathrm{prc}_{\mathrm{loop}}(t_1, t_2)$, if moreover $t_1 < t_2$.

**Theorem.** Let $\sigma$ be a winning strategy for a [Petri game](petri-games-and-winning-strategies.md) in which every transition produces at least one place, that is, $\mathit{post}(t) \ne \varnothing$ for every transition $t$ of the game, and let $t_1, t_2$ be transitions of $\sigma$ with $\mathrm{prc}(t_1, t_2)$. Then $\mathrm{lkc}(t_2)$ is [imitable](cut-and-glue-and-imitable-cuts.md) by $\mathrm{lkc}(t_1)$, and $\mathrm{lkc}(t_1)$ is imitable by $\mathrm{lkc}(t_2)$.

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [Cuts, futures and last known cuts of a branching process](cuts-futures-and-last-known-cuts.md)
- [Cut and glue of branching processes and imitable cuts](cut-and-glue-and-imitable-cuts.md)

## Proof depends on

None.

## Expansion

A good expansion adds pages for: for every transition $t$ of $\sigma$, $\mathrm{lkc}(t)$ is a cut of $\sigma$; the cut and glued process $\sigma_{\mathrm{lkc}(t_1) \to \mathrm{lkc}(t_2)}$ is a branching process; and the futures $\mathrm{Fut}(\sigma, \mathrm{lkc}(t_1))$ and $\mathrm{Fut}(\sigma, \mathrm{lkc}(t_2))$ agree, up to renaming, outside the causal successors of $t_1$ and $t_2$.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: Definition 3.2 of partial repetition cuts and loops, and Lemma 3.2 with its proof (§3, p. 122); Figure 5 (§3, p. 123). <https://arxiv.org/abs/2310.01000v1>
