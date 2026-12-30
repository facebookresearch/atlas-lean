# Synchronisation equivalent cuts are imitable

In a maximally repeated winning strategy for a Petri game, either of two synchronisation equivalent last known cuts can take over the future of the other.

**Theorem.** Let $t_1, t_2$ be transitions of a maximally repeated winning strategy $\sigma$ for a [Petri game](petri-games-and-winning-strategies.md) with $\mathrm{sqc}(t_1, t_2)$, as in [Maximally repeated strategies, synchronisation segments and synchronisation equivalent cuts](synchronisation-segments-and-equivalent-cuts.md). Then $\mathrm{lkc}(t_2)$ is [imitable](cut-and-glue-and-imitable-cuts.md) by $\mathrm{lkc}(t_1)$, and $\mathrm{lkc}(t_1)$ is imitable by $\mathrm{lkc}(t_2)$.

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [Cuts, futures and last known cuts of a branching process](cuts-futures-and-last-known-cuts.md)
- [Cut and glue of branching processes and imitable cuts](cut-and-glue-and-imitable-cuts.md)
- [Maximally repeated strategies, synchronisation segments and synchronisation equivalent cuts](synchronisation-segments-and-equivalent-cuts.md)

## Proof depends on

- [Partial repetition cuts are imitable](partial-repetition-cuts-are-imitable.md)

## Expansion

The source's proof (p. 123) refers to the proof for [partial repetition cuts](partial-repetition-cuts-are-imitable.md). A good expansion adds pages for: for every transition $t$ of $\sigma$, $\mathrm{lkc}(t)$ is a cut of $\sigma$; and the steps of that argument in this setting: that $\sigma_{\mathrm{lkc}(t_1) \to \mathrm{lkc}(t_2)}$ is a branching process, that it differs from $\sigma$, up to renaming, only in causal successors of $t_2$, and that a violation of one of the four properties of a winning strategy in $\sigma_{\mathrm{lkc}(t_1) \to \mathrm{lkc}(t_2)}$ gives a violation in $\sigma$.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: Lemma 3.3 with its proof (§3, p. 123). <https://arxiv.org/abs/2310.01000v1>
