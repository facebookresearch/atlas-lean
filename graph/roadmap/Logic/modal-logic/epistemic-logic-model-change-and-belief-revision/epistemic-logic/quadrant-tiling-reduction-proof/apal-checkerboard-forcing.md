# APAL checkerboard forcing

Let $M = (S, \sim, V)$ be an [S5](../is-s5.md) [epistemic model](../model.md) for the square agent $s$ and the edge agent $e$, and let $\Pi$ consist of the colour atoms and the labels. Let $w \in S$ satisfy $CB_{apa} \wedge \mathrm{card}$ in [APAL](../quantified-public-announcement-logics.md), with $CB_{apa}$ and $\mathrm{card}$ the [checkerboard-forcing formula and suit disjunction](checkerboard-forcing-formulas.md). Using [composite programs](composite-programs.md), let $U$ be the set of worlds in all squares reached from $w$'s square by one step to the right, up, to the left or down:

$$
U = wR(s; r?; e; \ell?; s) \cup wR(s; u?; e; d?; s) \cup wR(s; \ell?; e; r?; s) \cup wR(s; d?; e; u?; s).
$$

Then, for every $n \in \mathbb N$:

1. every $t \in U$ satisfying $\mathrm{card}$ has some $v \sim_e w$ with $v \in \|t\|^\Pi_n$;
2. every $t \in wR(s; r?; e; \ell?; s; u?; e; d?; s; \ell?; e; r?; s; d?; e; u?)$, reached by going right, up, left and down, has some $v \sim_s t$ with $v \in \|w\|^\Pi_n$, and every $t' \in wR(s; r?; e; \ell?; s; u?; e; d?; s; \ell?; e; r?; s; d?)$, reached by going right, up and left and ending at a $d$-world, has such a $t \sim_e t'$;
3. every square reached from $w$'s square by finitely many steps to the right, up, to the left or down contains some $t$ that has some $v \sim_e w$ with $v \in \|t\|^\Pi_n$.

Here $\|x\|^\Pi_n$ is the class of $x$ under [$n$-$\Pi$-bisimilarity](../../../bisimulation/bounded-bisimilarity.md).

## Depends on

- [Checkerboard-forcing formulas and the reduction formula](checkerboard-forcing-formulas.md)
- [Composite programs on a two-agent epistemic model](composite-programs.md)
- [Bounded bisimilarity of worlds](../../../bisimulation/bounded-bisimilarity.md)
- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)
- [Epistemic models](../model.md)
- [Is S5](../is-s5.md)

## Proof depends on

- [Characteristic formulas of bounded bisimilarity](../../../bisimulation/characteristic-formula-of-bounded-bisimilarity.md)
- [Bounded bisimilarity preserves shallow formulas](../../../bisimulation/bounded-bisimilarity-preserves-shallow-formulas.md)

## Proof sketch

Take $w$ a $\heartsuit$-centre and the square to the right; the other suits and directions are similar. By the prefix $K_eK_sK_eK_s$ of $CB_{apa}$, the neighbouring squares satisfy $\mathrm{local}$ too, and its conjunct $\mathrm{adj}$ there fixes the suits of the squares to the left and below.

1. Suppose some $\clubsuit$-world $t$ there has no $n$-bisimilar world in $w$'s edge class, and let $\varphi$ characterize $\|t\|_n$.
   - Announce $\clubsuit \to \varphi$. It holds at $w$ and at the side worlds between the two squares, and at $t$. It fails at every $\clubsuit$-centre that the edge agent confuses with $w$.
   - After it, the edge agent knows $\neg\clubsuit$ at $w$, while a $\clubsuit$-world survives to the right. This contradicts $\mathrm{ck}_{apa}$.
2. The conjunct $\mathrm{ret}$ of $\mathrm{cyc}_{apa}$ gives $t$ for $t'$. For the first half, consider a right–up–left–down chain from $w$ to $t$. The formula $\mathrm{local}$ holds at every centre in $w$'s edge class. By part 3 and the preservation lemma it also holds in the squares of the chain, since it has finite modal depth and the same truth value at all worlds of a square: each of its conjuncts begins with $K_s$.
   - If the chain's end $t$ had no world in its square $n$-bisimilar to $w$, announce $\heartsuit \to \varphi$, with $\varphi$ characterizing $\|w\|_n$.
   - The chain survives, and the edge agent's last square then contains no $\heartsuit$. This contradicts $c_{apa}(\heartsuit)$.
3. Induct on the number of steps, for all $n$ at once; without a step take $t = v = w$. Let a square contain a world $z$ that is $(n+3)$-bisimilar to some $y \sim_e w$, and let $z \sim_s \alpha \sim_e \beta$ be a step to a next square, with $\alpha$ and $\beta$ on the two facing sides.
   - Copied to $y$, this is a step $y \sim_s \alpha' \sim_e \beta'$ in the same direction, with $\beta'$ $(n+1)$-bisimilar to $\beta$.
   - The formula $CB_{apa}$ begins with $K_e$, so it holds at $y$, and by $\mathrm{edge}$ all worlds in $w$'s edge class are centres. So part 1 applies at $y$. It gives a centre $t' \sim_s \beta'$ that is $n$-bisimilar to some $v \sim_e w$.
   - Copied back from $\beta'$ to $\beta$, this gives a world $t \sim_s \beta$ of the next square that is $n$-bisimilar to $t'$, and so to $v$.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §5.1, Lemma 5.2 and its proof, pp. 22–26 (Figure 5, p. 25). Part 3 is taken from the proof of part 2 there, which follows the walk square by square. There $CB_{apa}$ has the shorter prefix $K_eK_s$, for which part 1 fails to the left and below, and no conjunct $\mathrm{ret}$, without which no $t$ need exist; see the remarks on the [forcing formulas](checkerboard-forcing-formulas.md).
