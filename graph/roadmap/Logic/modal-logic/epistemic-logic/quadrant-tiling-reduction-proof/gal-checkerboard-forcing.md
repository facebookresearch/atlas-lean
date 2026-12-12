# GAL checkerboard forcing

Let $M = (S, \sim, V)$ be an [S5](../is-s5.md) [epistemic model](../model.md) for the square agent $s$ and the edge agent $e$, and let $\Pi$ consist of the colour atoms and the labels. Let $w \in S$ satisfy $CB_{ga} \wedge \mathrm{card}$ in [GAL](../quantified-public-announcement-logics.md), with $CB_{ga}$ and $\mathrm{card}$ the [checkerboard-forcing formula and suit disjunction](checkerboard-forcing-formulas.md). Using [composite programs](composite-programs.md), let $U$ be the set of worlds in the four squares adjacent to $w$'s square:

$$
U = wR(s; r?; e; \ell?; s) \cup wR(s; u?; e; d?; s) \cup wR(s; \ell?; e; r?; s) \cup wR(s; d?; e; u?; s).
$$

Then, for every $n \in \mathbb N$:

1. for every $t' \in U$ there are $t \sim_s t'$ and $v \sim_e w$ with $v \in \|t\|^\Pi_n$;
2. for every $t \in wR(s; r?; e; \ell?; s; u?; e; d?; s; \ell?; e; r?; s; d?)$, reached by going right, up and left and ending at a $d$-world, there are $v \sim_e t$ satisfying $u$ and $x \sim_s v$ with $x \in \|w\|^\Pi_n$.

Here $\|y\|^\Pi_n$ is the class of $y$ under [$n$-$\Pi$-bisimilarity](../../bisimulation/bounded-bisimilarity.md).

## Depends on

- [Checkerboard-forcing formulas and the reduction formula](checkerboard-forcing-formulas.md)
- [Composite programs on a two-agent epistemic model](composite-programs.md)
- [Bounded bisimilarity of worlds](../../bisimulation/bounded-bisimilarity.md)
- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)
- [Epistemic models](../model.md)
- [Is S5](../is-s5.md)

## Proof depends on

- [Finitely many bounded bisimilarity types](../../bisimulation/finitely-many-bounded-bisimilarity-types.md)
- [Bounded bisimilarity preserves shallow formulas](../../bisimulation/bounded-bisimilarity-preserves-shallow-formulas.md)

## Proof sketch

Both parts argue by contradiction, using an announcement that one agent knows to be true.

1. Take finitely many formulas $\varphi_a$ covering the bounded bisimilarity types of the worlds in $w$'s edge class, and let $\psi = K_e(\ell \vee r \vee \bigvee_a \varphi_a)$.
   - The edge agent knows $\psi$ at $w$, and announcing it keeps the side worlds.
   - If part 1 failed for some $t'$, it would remove every suit world of $t'$'s square, contradicting $\mathrm{ck}_{ga}$.
2. Part 1 and the preservation lemma show that the chain's worlds satisfy $\mathrm{local}$.
   - The square agent then announces $K_s(\heartsuit \to K_s\bigvee_a\varphi_a)$, with $\varphi_a$ covering the types of $w$'s square.
   - The chain survives, and if part 2 failed the last square would contain no $\heartsuit$. This contradicts $\mathrm{cyc}_{ga}$.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §5.2, Lemma 5.3 and its proof, pp. 28–30, with the comparison of $\mathrm{ck}_{ga}$ and $\mathrm{ck}_{apa}$ on p. 27.
