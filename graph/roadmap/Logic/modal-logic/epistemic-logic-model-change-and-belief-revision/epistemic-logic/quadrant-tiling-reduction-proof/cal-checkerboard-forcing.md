# CAL checkerboard forcing

Let $M = (S, \sim, V)$ be an [S5](../is-s5.md) [epistemic model](../model.md) for the square agent $s$ and the edge agent $e$, and let $\Pi$ consist of the colour atoms and the labels. Let $w \in S$ satisfy $CB_{ca} \wedge \mathrm{card}$ in [CAL](../quantified-public-announcement-logics.md), with $CB_{ca}$ and $\mathrm{card}$ the [checkerboard-forcing formula and suit disjunction](checkerboard-forcing-formulas.md). Using [composite programs](composite-programs.md), let $U$ be the set of worlds in all squares reached from $w$'s square by one step to the right, up, to the left or down:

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

- [Characteristic formulas of bounded bisimilarity](../../../bisimulation/characteristic-formula-of-bounded-bisimilarity.md)
- [Finitely many bounded bisimilarity types](../../../bisimulation/finitely-many-bounded-bisimilarity-types.md)
- [Bounded bisimilarity preserves shallow formulas](../../../bisimulation/bounded-bisimilarity-preserves-shallow-formulas.md)

## Proof sketch

The statement and the plan are those of the [GAL case](gal-checkerboard-forcing.md), with each announcement made by the coalition of both agents, so of the form $K_s\psi_s \wedge K_e\psi_e$. Below, the edge agent announces only the trivial $K_e\top$, so that an announcement keeps or deletes whole squares. Take $w$ a $\heartsuit$-centre.

1. Let $Q$ be a square to the right. By $\mathrm{adj}$ and $\mathrm{oneSuit}$ its suit is $\clubsuit$. Suppose that no world of $Q$ is $n$-bisimilar to a world of $w$'s edge class. Let $\varphi$ be the disjunction of the formulas that characterize the classes $\|t\|_n$ of the $\clubsuit$-worlds $t$ of $Q$, of which there are finitely many up to equivalence.
   - The coalition announces $K_s(\clubsuit \to \varphi)$. It is true in $Q$ and in $w$'s square, which contains no $\clubsuit$, so both squares survive.
   - It is false at every $\clubsuit$-world of $w$'s edge class, since such a world does not satisfy $\varphi$. So afterwards the edge agent knows $\neg\clubsuit$ at $w$, while $Q$ still contains $\clubsuit$. This contradicts $\mathrm{ck}_{ca}$.
   - The other suits and directions are similar. By the prefix $K_eK_sK_eK_s$ of $CB_{ca}$ the neighbouring squares satisfy $\mathrm{local}$ too, and its conjunct $\mathrm{adj}$ there fixes the suits of the squares to the left and below.
2. The formula $\mathrm{local}$ holds at every centre in $w$'s edge class. By part 3 and the preservation lemma it also holds in the squares of the chain, since it has finite modal depth and the same truth value at all worlds of a square: each of its conjuncts begins with $K_s$.
   - The coalition announces $K_s(\heartsuit \to \hat K_s\varphi)$, with $\varphi$ characterizing $\|w\|_n$. This is true in $w$'s square, and in the next three squares, which contain no $\heartsuit$, so the chain survives up to $t$.
   - By $\mathrm{cyc}_{ca}$ some $u$-world $v \sim_e t$ then survives with a $\heartsuit$-world in its square. The announcement is true there, so this square contains a world that is $n$-bisimilar to $w$.
3. As in the GAL case, by induction on the number of steps. The formula $CB_{ca}$ begins with $K_e$ too, so part 1 applies at every centre in $w$'s edge class.

## Remarks

Part 1 speaks of some world of each reached square, not of every centre. Give each square of a $2 \times 2$ periodic board two centres with the suit of the square, a red one and a blue one, and let the red centres form one edge class and the blue centres another. A joint announcement that is true at a red centre and at some world of a square is true at the red centre of this square, so it keeps a centre in every square of which it keeps a world. Hence $CB_{ca}$ holds at every centre. But no blue centre is $0$-bisimilar to a world in the edge class of a red one.

The version read states parts 1 and 2 as in the APAL case, for its own formula $c_{ca}$. With that formula part 2 fails as well; see the remarks on the [forcing formulas](checkerboard-forcing-formulas.md).

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §5.3, Lemma 5.4 and its proof, pp. 31–33. Part 3 is taken from the proof of part 2 there, which refers to the APAL case.
