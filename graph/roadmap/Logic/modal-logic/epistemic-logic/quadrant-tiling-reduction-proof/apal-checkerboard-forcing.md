# APAL checkerboard forcing

Let $M = (S, \sim, V)$ be an [S5](../is-s5.md) [epistemic model](../model.md) for the square agent $s$ and the edge agent $e$, and let $\Pi$ consist of the colour atoms and the labels. Let $w \in S$ satisfy $CB_{apa} \wedge \mathrm{card}$ in [APAL](../quantified-public-announcement-logics.md), with $CB_{apa}$ and $\mathrm{card}$ the [checkerboard-forcing formula and suit disjunction](checkerboard-forcing-formulas.md). Using [composite programs](composite-programs.md), let $U$ be the set of worlds in the four squares adjacent to $w$'s square:

$$
U = wR(s; r?; e; \ell?; s) \cup wR(s; u?; e; d?; s) \cup wR(s; \ell?; e; r?; s) \cup wR(s; d?; e; u?; s).
$$

Then, for every $n \in \mathbb N$:

1. every $t \in U$ satisfying $\mathrm{card}$ has some $v \sim_e w$ with $v \in \|t\|^\Pi_n$;
2. every $t \in wR(s; r?; e; \ell?; s; u?; e; d?; s; \ell?; e; r?; s; d?; e; u?)$, reached by going right, up, left and down, has some $v \sim_s t$ with $v \in \|w\|^\Pi_n$.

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

Take $w$ a $\heartsuit$-centre and the square to the right; the other suits and directions are similar.

1. Suppose some $\clubsuit$-world $t$ there has no $n$-bisimilar world in $w$'s edge class, and let $\varphi$ characterize $\|t\|_n$.
   - Announce $\clubsuit \to \varphi$. It holds at $w$ and at the side worlds between the two squares, and at $t$. It fails at every $\clubsuit$-centre that the edge agent confuses with $w$.
   - After it, the edge agent knows $\neg\clubsuit$ at $w$, while a $\clubsuit$-world survives to the right. This contradicts $\mathrm{ck}_{apa}$.
2. First, part 1 and the preservation lemma show that every world on the right–up–left–down chain satisfies $\mathrm{local}$.
   - If the chain's end $t$ had no world in its square $n$-bisimilar to $w$, announce $\heartsuit \to \varphi$, with $\varphi$ characterizing $\|w\|_n$.
   - The chain survives, and the edge agent's last square then contains no $\heartsuit$. This contradicts $c_{apa}(\heartsuit)$.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §5.1, Lemma 5.2 and its proof, pp. 22–26 (Figure 5, p. 25).
