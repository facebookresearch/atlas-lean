# Monadically stable classes have bounded Flipper wins

Let $\mathcal C$ be a monadically stable class of simple undirected graphs. Then for every radius $r\in\mathbb N$ there is a bound $k\in\mathbb N$ such that on every nonempty graph $G\in\mathcal C$ Flipper has a strategy that wins [the Flipper game](radius-flipper-game.md) of radius $r$ within $k$ rounds, whatever Localizer plays. The bound depends only on $\mathcal C$ and $r$, not on $G$ or on Localizer's choices. The class need not be hereditary, and its graphs need not be finite.

This is the forward direction of [the Flipper game characterization](characterization.md).

## Depends on

- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)
- [The Flipper game at fixed radius](radius-flipper-game.md)

## Proof depends on

- [Predictable flip-flatness](predictable-flip-flatness.md)
- [The batched Flipper game](batched-flipper-game.md)
- [Batched Flipper wins give single-flip wins](batched-wins-give-single-flip-wins.md)
- [A radius ball meets a scattered set at most once](ball-meets-scattered-set.md)

## Remarks

The source's claims beyond the statement above.

- Theorem 6 gives one Flipper strategy that achieves the bound $k$ on every graph of $\mathcal C$, and each of its moves on an $n$-vertex graph of $\mathcal C$ can be computed in time $O_{\mathcal C,r}(n^2)$, with a factor depending only on $\mathcal C$ and $r$ (p. 128:6).
- The source's combinatorial proof is an outline (§4, pp. 128:14–16). It works in the variant where Flipper may apply in each round a number of flips bounded in terms of the round's index, whose wins give wins in the game above (§2, “Batched flipping,” p. 128:8). Flipper fixes a linear order $\preceq$ of $V(G)$ and keeps the set $X$ of vertices that Localizer plays at the start of each era. In an era, for each 5-element subset $Z$ of $X$ he spends two rounds: he applies the flips of $\mathrm{Predict}_{2r}(G,\preceq,Z)$ from [predictable flip-flatness](predictable-flip-flatness.md), then applies them again; a last round isolates the vertices of $X$. If Localizer then picks an isolated vertex, the next ball is a singleton and Flipper wins at the following round; otherwise the vertex lies outside $X$ and is added to it. If the play lasted $N$ eras with $\alpha_{2r}(N)\ge 7$, the pair $\mathrm{FF}_{2r}(G,\preceq,X)$ would give seven vertices $v_1,\dots,v_7$, in the order they were added, that the flips $\mathrm{Predict}_{2r}(G,\preceq,\{v_1,\dots,v_5\})$ put pairwise more than $2r$ apart; in the era after $v_5$ was added Flipper tried those flips, and the next ball of radius $r$ kept at most one of $v_6,v_7$, although both were played later (pp. 128:15–16).
- Flip-flatness alone gives boundedly many flips that put many of Localizer's earlier vertices more than $2r$ apart, but no control over how the flipped graph is disconnected apart from that, so it is not clear that applying those flips simplifies the game (§4, p. 128:14).
- The source sketches a second, model-theoretic proof: every graph in the elementary closure of a monadically stable class (every model of its theory) is $r$-separable, that is, has finite separators in the sense of Definition 11 (p. 128:11; Corollary 15, p. 128:12); when every such graph is $2r$-separable, Flipper wins the confining game with qf-definable separation of radius $2r$ within a bounded number of rounds on every graph of the class (Theorem 16, pp. 128:12–14); and such wins give wins in the game above at radius $r$ (Lemma 10, p. 128:11).
- The theorem is an analogue of the Splitter game characterization of nowhere dense classes, where Splitter deletes a vertex in place of a flip (Theorem 3, p. 128:4).

Other pages state these related results: [Nowhere dense classes are stable](../monotone-nowhere-dense-tameness/nowhere-dense-implies-stable.md), and the converse of the theorem above is [Monadic stability from bounded wins in the shrinking game](monadic-stability-from-shrinking-wins.md).

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, classes of graphs as arbitrary sets of graphs, p. 128:2; Theorem 4 (forward direction), p. 128:4; Theorem 6, p. 128:6; graphs not necessarily finite, §2, p. 128:7; §2, “Batched flipping,” p. 128:8; §4, pp. 128:14–16.
