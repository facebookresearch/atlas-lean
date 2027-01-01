# Synchronisation equivalent cuts need not be imitable

In a maximally repeated winning strategy for a Petri game, putting a copy of the future of one last known cut in place of the future of a synchronisation equivalent one can give a process that is not a winning strategy.

**Refuted statement.** Let $t_1, t_2$ be transitions of a maximally repeated winning strategy $\sigma$ for a [Petri game](petri-games-and-winning-strategies.md) with $\mathrm{sqc}(t_1, t_2)$, as in [Maximally repeated strategies, synchronisation segments and synchronisation equivalent cuts](synchronisation-segments-and-equivalent-cuts.md). Then $\mathrm{lkc}(t_2)$ is [imitable](cut-and-glue-and-imitable-cuts.md) by $\mathrm{lkc}(t_1)$, and $\mathrm{lkc}(t_1)$ is imitable by $\mathrm{lkc}(t_2)$.

**Theorem.** This statement is false, even for games in which every transition produces at least one place and for transitions $t_1, t_2$ with only one synchronisation segment each: in the following example $\mathrm{sqc}(t_1, t_2)$ holds, but $\mathrm{lkc}(t_2)$ is not imitable by $\mathrm{lkc}(t_1)$.

- *Game.* The system places are $x$ and $y$, and the environment places are $i$, $u$, $v$ and $z$. The initial marking is $\{i\}$, and the only bad marking is $\{v, z\}$. The transitions are $a$ from $\{i\}$ to $\{u, y\}$, $b$ from $\{i\}$ to $\{v, x\}$, $c_1$ from $\{u\}$ to $\{x\}$, $c_2$ from $\{v\}$ to $\{y\}$, $s$ from $\{x\}$ to $\{z\}$, $\ell_y$ from $\{y\}$ to $\{y\}$ and $\ell_z$ from $\{z\}$ to $\{z\}$.
- *Strategy.* $\sigma$ allows both $a$ and $b$. After $a$, the system player on $y$ refuses $\ell_y$; then $c_1$ and $s$ occur, and $\ell_z$ again and again. After $b$, the system player on $x$ refuses $s$; then $c_2$ occurs, and $\ell_y$ again and again. Let $t_1$ and $t_2$ be the transitions of $\sigma$ with images $c_1$ and $c_2$.
- *Failure.* Both last known cuts have the marking $\{x, y\}$. All transitions in their futures satisfy condition (a) for segments, so the only synchronisation segment of $t_1$, and of $t_2$, consists of the two places of the cut without any transition, and $\mathrm{sqc}(t_1, t_2)$ holds. But $t_1$ produces the place with image $x$, and $t_2$ the place with image $y$. In $\sigma_{\mathrm{lkc}(t_1) \to \mathrm{lkc}(t_2)}$ a copy of $s$ therefore consumes the place with image $x$ that $b$ produces. Firing $b$ and then this copy, before $t_2$, marks $v$ and $z$ together.

An isomorphism of segments does not tell which places of a last known cut the transition itself has produced. No corrected form of the refuted statement is claimed here.

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [Cuts, futures and last known cuts of a branching process](cuts-futures-and-last-known-cuts.md)
- [Cut and glue of branching processes and imitable cuts](cut-and-glue-and-imitable-cuts.md)
- [Maximally repeated strategies, synchronisation segments and synchronisation equivalent cuts](synchronisation-segments-and-equivalent-cuts.md)

## Proof depends on

None.

## Expansion

The source's proof of its lemma (p. 123) refers to the proof for [partial repetition cuts](partial-repetition-cuts-are-imitable.md). The steps of that argument in this setting are: that $\sigma_{\mathrm{lkc}(t_1) \to \mathrm{lkc}(t_2)}$ is a branching process, that it differs from $\sigma$, up to renaming, only in causal successors of $t_2$, and that a violation of one of the four properties of a winning strategy in $\sigma_{\mathrm{lkc}(t_1) \to \mathrm{lkc}(t_2)}$ gives a violation in $\sigma$. With the definitions used here, the second step fails in the example, because the copy of $s$ is not a causal successor of $t_2$. A good expansion finds a condition on $t_1$ and $t_2$ under which this step holds, and adds pages for these steps under that condition and for: for every transition $t$ of $\sigma$, $\mathrm{lkc}(t)$ is a cut of $\sigma$.

## Sources

- The counterexample is derived here. The refuted statement and the notions in it follow P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: Lemma 3.3 with its proof (§3, p. 123). The refutation is for the definitions on the pages above; whether the source's lemma holds with the source's own definitions is not examined here. <https://arxiv.org/abs/2310.01000v1>
