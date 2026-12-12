# CAL checkerboard forcing

Let $M = (S, \sim, V)$ be an [S5](../is-s5.md) [epistemic model](../model.md) for the square agent $s$ and the edge agent $e$, and let $\Pi$ consist of the colour atoms and the labels. Let $w \in S$ satisfy $CB_{ca} \wedge \mathrm{card}$ in [CAL](../quantified-public-announcement-logics.md), with $CB_{ca}$ and $\mathrm{card}$ the [checkerboard-forcing formula and suit disjunction](checkerboard-forcing-formulas.md). Using [composite programs](composite-programs.md), let $U$ be the set of worlds in the four squares adjacent to $w$'s square:

$$
U = wR(s; r?; e; \ell?; s) \cup wR(s; u?; e; d?; s) \cup wR(s; \ell?; e; r?; s) \cup wR(s; d?; e; u?; s).
$$

Then, for every $n \in \mathbb N$:

1. every $t \in U$ satisfying $\mathrm{card}$ has some $v \sim_e w$ with $v \in \|t\|^\Pi_n$;
2. every $t \in wR(s; r?; e; \ell?; s; u?; e; d?; s; \ell?; e; r?; s; d?; e; u?)$ has some $v \sim_s t$ with $v \in \|w\|^\Pi_n$.

Here $\|x\|^\Pi_n$ is the class of $x$ under [$n$-$\Pi$-bisimilarity](../../bisimulation/bounded-bisimilarity.md).

## Depends on

- [Checkerboard-forcing formulas and the reduction formula](checkerboard-forcing-formulas.md)
- [Composite programs on a two-agent epistemic model](composite-programs.md)
- [Bounded bisimilarity of worlds](../../bisimulation/bounded-bisimilarity.md)
- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)
- [Epistemic models](../model.md)
- [Is S5](../is-s5.md)

## Proof depends on

- [Characteristic formulas of bounded bisimilarity](../../bisimulation/characteristic-formula-of-bounded-bisimilarity.md)
- [Bounded bisimilarity preserves shallow formulas](../../bisimulation/bounded-bisimilarity-preserves-shallow-formulas.md)

## Proof sketch

The argument is that of the APAL case, with each announcement made by the coalition of both agents. Take $w$ a $\heartsuit$-centre and the square to the right.

1. With $\varphi$ characterizing $\|t\|_n$, the edge agent knows $\clubsuit \to \neg\varphi$ at $w$.
   - The coalition announces this knowledge together with the trivial knowledge $K_s\top$ of the square agent.
   - After it, the edge agent knows $\neg\clubsuit$ while a $\clubsuit$-world survives to the right. This contradicts $\mathrm{ck}_{ca}$.
2. As in the APAL case, with the announcement $\heartsuit \to \hat K_s\varphi$, $\varphi$ characterizing $\|w\|_n$; it contradicts $c_{ca}(\heartsuit)$.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §5.3, Lemma 5.4 and its proof, pp. 31–33.
