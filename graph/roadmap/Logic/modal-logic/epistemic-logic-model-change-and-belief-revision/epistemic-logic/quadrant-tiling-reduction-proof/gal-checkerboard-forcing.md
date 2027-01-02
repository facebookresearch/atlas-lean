# GAL checkerboard forcing

Let $M = (S, \sim, V)$ be an [S5](../is-s5.md) [epistemic model](../model.md) for the square agent $s$ and the edge agent $e$, and let $\Pi$ consist of the colour atoms and the labels. Let $w \in S$ satisfy $CB_{ga} \wedge \mathrm{card}$ in [GAL](../quantified-public-announcement-logics.md), with $CB_{ga}$ and $\mathrm{card}$ the [checkerboard-forcing formula and suit disjunction](checkerboard-forcing-formulas.md). Using [composite programs](composite-programs.md), let $U$ be the set of worlds in all squares reached from $w$'s square by one step to the right, up, to the left or down:

$$
U = wR(s; r?; e; \ell?; s) \cup wR(s; u?; e; d?; s) \cup wR(s; \ell?; e; r?; s) \cup wR(s; d?; e; u?; s).
$$

Then, for every $n \in \mathbb N$:

1. for every $t' \in U$ there are $t \sim_s t'$ and $v \sim_e w$ with $v \in \|t\|^\Pi_n$;
2. for every $t \in wR(s; r?; e; \ell?; s; u?; e; d?; s; \ell?; e; r?; s; d?)$, reached by going right, up and left and ending at a $d$-world, there are $v \sim_e t$ satisfying $u$ and $x \sim_s v$ with $x \in \|w\|^\Pi_n$;
3. every square reached from $w$'s square by finitely many steps to the right, up, to the left or down contains some $t$ that has some $v \sim_e w$ with $v \in \|t\|^\Pi_n$.

Here $\|y\|^\Pi_n$ is the class of $y$ under [$n$-$\Pi$-bisimilarity](../../../bisimulation/bounded-bisimilarity.md).

## Depends on

- [Checkerboard-forcing formulas and the reduction formula](checkerboard-forcing-formulas.md)
- [Composite programs on a two-agent epistemic model](composite-programs.md)
- [Bounded bisimilarity of worlds](../../../bisimulation/bounded-bisimilarity.md)
- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)
- [Epistemic models](../model.md)
- [Is S5](../is-s5.md)

## Proof depends on

- [Finitely many bounded bisimilarity types](../../../bisimulation/finitely-many-bounded-bisimilarity-types.md)
- [Characteristic formulas of bounded bisimilarity](../../../bisimulation/characteristic-formula-of-bounded-bisimilarity.md)
- [Bounded bisimilarity preserves shallow formulas](../../../bisimulation/bounded-bisimilarity-preserves-shallow-formulas.md)

## Proof sketch

Parts 1 and 2 use an announcement that one agent knows to be true; part 1 argues by contradiction. Part 3 follows from part 1 and is used for part 2.

1. Take finitely many formulas $\varphi_a$ covering the bounded bisimilarity types of the worlds in $w$'s edge class, and let $\psi = K_e(\ell \vee r \vee \bigvee_a \varphi_a)$ for a step to the right or left; for a step up or down take $u \vee d$ in place of $\ell \vee r$.
   - The edge agent knows $\psi$ at $w$, and announcing it keeps the left and right sides for a horizontal step, the upper and lower sides for a vertical one.
   - If part 1 failed for some $t'$, it would remove every suit world of $t'$'s square, contradicting $\mathrm{ck}_{ga}$.
2. The formula $\mathrm{local}$ holds at every centre in $w$'s edge class. By part 3 and the preservation lemma it also holds in the squares of the chain, since it has finite modal depth and the same truth value at all worlds of a square: each of its conjuncts begins with $K_s$.
   - Take $w$ a $\heartsuit$-centre. The square agent announces $K_s(\heartsuit \to \hat K_s\varphi)$, with $\varphi$ characterizing $\|w\|_n$. This is true in $w$'s square, and in the next three squares, which contain no $\heartsuit$, so the chain survives up to $t$.
   - By $\mathrm{cyc}_{ga}$ some $u$-world $v \sim_e t$ then survives with a $\heartsuit$-world in its square. The announcement is true there, so this square contains a world that is $n$-bisimilar to $w$.
   - It would not do to announce that the worlds of a $\heartsuit$-square have types of $w$'s square: this square may have other $\heartsuit$-worlds, which need not be $n$-bisimilar to $w$.
3. Induct on the number of steps, for all $n$ at once; without a step take $t = v = w$. Let a square contain a world $z$ that is $(n+3)$-bisimilar to some $y \sim_e w$, and let $z \sim_s \alpha \sim_e \beta$ be a step to a next square, with $\alpha$ and $\beta$ on the two facing sides.
   - Copied to $y$, this is a step $y \sim_s \alpha' \sim_e \beta'$ in the same direction, with $\beta'$ $(n+1)$-bisimilar to $\beta$.
   - The formula $CB_{ga}$ begins with $K_e$, so it holds at $y$, and by $\mathrm{edge}$ all worlds in $w$'s edge class are centres. So part 1 applies at $y$. It gives a world $t' \sim_s \beta'$ that is $n$-bisimilar to some $v \sim_e w$.
   - Copied back from $\beta'$ to $\beta$, this gives a world $t \sim_s \beta$ of the next square that is $n$-bisimilar to $t'$, and so to $v$.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §5.2, Lemma 5.3 and its proof, pp. 28–30, with the comparison of $\mathrm{ck}_{ga}$ and $\mathrm{ck}_{apa}$ on p. 27. Part 3 is taken from the proof of part 2 there, which follows the walk square by square.
