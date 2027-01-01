# Checkerboard-forcing formulas and the reduction formula

Fix the square agent $s$, the edge agent $e$ and the labels of the [local checkerboard formula](checkerboard-local-formula.md). Write $\hat K_a\varphi$ for $\neg K_a\neg\varphi$ and $\mathrm{card} = \heartsuit \vee \clubsuit \vee \diamondsuit \vee \spadesuit$. The *suit triples* $(\heartsuit, \clubsuit, \spadesuit)$, $(\clubsuit, \heartsuit, \diamondsuit)$, $(\diamondsuit, \spadesuit, \clubsuit)$ and $(\spadesuit, \diamondsuit, \heartsuit)$ list a suit, the suit of its right-hand neighbour and the suit of its upper neighbour. The operators below are those of [APAL, GAL and CAL](../quantified-public-announcement-logics.md):
- $\Box$, the arbitrary announcement;
- $[\{a\}]$, the group announcement by the single agent $a$;
- $[\langle\{s, e\}\rangle]$, the coalition announcement by both agents.

**APAL.** Let

$$
c_{apa}(X) = X \to \Box\, K_s(r \to K_e(\ell \to K_s(u \to K_e(d \to K_s(\ell \to K_e(r \to K_s(d \to K_e(u \to \hat K_s X)))))))),
$$

and let $t_{apa}(X, Y, Z)$ be the formula that $X$ implies the conjunction of

$$
\begin{aligned}
&\Box(K_e\neg Y \to K_s(r \to K_e(\ell \to K_s\neg Y))), &&\Box(K_e\neg Z \to K_s(u \to K_e(d \to K_s\neg Z))),\\
&\Box(K_e\neg Y \to K_s(\ell \to K_e(r \to K_s\neg Y))), &&\Box(K_e\neg Z \to K_s(d \to K_e(u \to K_s\neg Z))).
\end{aligned}
$$

Let $\mathrm{ret}$ be the following formula. It contains no announcement, and it says that after steps to the right, up and left a step down is possible.

$$
\mathrm{ret} = K_s(r \to K_e(\ell \to K_s(u \to K_e(d \to K_s(\ell \to K_e(r \to K_s(d \to \hat K_e u))))))).
$$

- $\mathrm{cyc}_{apa}$ is the conjunction of $\mathrm{ret}$ and of $c_{apa}(X)$ over the four suits.
- $\mathrm{ck}_{apa}$ is the conjunction of $t_{apa}$ over the four suit triples.
- $CB_{apa} = K_eK_sK_eK_s(\mathrm{local} \wedge \mathrm{cyc}_{apa} \wedge \mathrm{ck}_{apa})$.

**GAL.** Let

$$
c_{ga}(X) = X \to [\{s\}]\, K_s(r \to K_e(\ell \to K_s(u \to K_e(d \to K_s(\ell \to K_e(r \to K_s(d \to \hat K_e(u \wedge \hat K_s X)))))))),
$$

$$
t_{ga}(X, Y, Z) = X \to [\{e\}]\, K_s\bigl((r \to K_e(\ell \to \hat K_s Y)) \wedge (u \to K_e(d \to \hat K_s Z)) \wedge (\ell \to K_e(r \to \hat K_s Y)) \wedge (d \to K_e(u \to \hat K_s Z))\bigr).
$$

- $\mathrm{cyc}_{ga}$ is the conjunction of $c_{ga}(X)$ over the four suits.
- $\mathrm{ck}_{ga}$ is the conjunction of $t_{ga}$ over the four suit triples.
- $CB_{ga} = K_eK_sK_eK_s(\mathrm{local} \wedge \mathrm{cyc}_{ga} \wedge \mathrm{ck}_{ga})$.

**CAL.** The formula $c_{ca}(X)$ is $c_{ga}(X)$ with $[\{s\}]$ replaced by $[\langle\{s, e\}\rangle]$, and $t_{ca}(X, Y, Z)$ is $t_{apa}(X, Y, Z)$ with each $\Box$ replaced by $[\langle\{s, e\}\rangle]$.
- $\mathrm{cyc}_{ca}$ and $\mathrm{ck}_{ca}$ are their conjunctions as above.
- $CB_{ca} = K_eK_sK_eK_s(\mathrm{local} \wedge \mathrm{cyc}_{ca} \wedge \mathrm{ck}_{ca})$.

**Reduction formula.** For a finite set $\Gamma$ of Wang tiles and $L \in \{\mathrm{APAL}, \mathrm{GAL}, \mathrm{CAL}\}$, the *reduction formula* is $\Phi^L_\Gamma = T_\Gamma \wedge CB_L \wedge \heartsuit$.
- $T_\Gamma$ is the [epistemic formula for Wang tile matching](../wang-tiling-formula.md).
- $CB_L$ is $CB_{apa}$, $CB_{ga}$ or $CB_{ca}$.

It is computed from $\Gamma$ by writing out these finite conjunctions and disjunctions.

## Depends on

- [Epistemic formula for the local checkerboard structure](checkerboard-local-formula.md)
- [Epistemic formula for Wang tile matching](../wang-tiling-formula.md)
- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)

## Remarks

The construction has a heart at the root, a tile-matching conjunct, and a logic-specific checkerboard conjunct. A square agent links each square's centre and sides, and an edge agent links facing sides and links the centres. Let $\Pi$ consist of the colour atoms, the four directions and the four centre suits (§5, p. 21, just before §5.1). For each finite depth $n$, the intended cycle condition compares the starting centre with a centre in the square reached after right–up–left–down, up to $n$-bisimilarity over $\Pi$. The reachability condition likewise compares a reachable centre with a world in the edge agent's class, up to $n$-bisimilarity over $\Pi$. The latter condition supplies the role of common knowledge for propagating the tiling conditions; it does not use a common-knowledge operator. The two-agent CAL construction uses the full coalition, so the complement has no nontrivial announcement to make.

The formula $c_{ga}$ is the corrected one of the version read, which ends with $\hat K_e(u \wedge \hat K_s X)$. In three points the formulas above differ from that version: the prefixes of the formulas $CB_L$ are longer, the last step of $c_{ca}$ is another one, and $\mathrm{cyc}_{apa}$ has the additional conjunct $\mathrm{ret}$.

**The prefixes.** For APAL the version read has $K_eK_s$. Then $\mathrm{local}$ need not hold in the squares to the left of and below the squares of the root's edge class, nothing fixes their suits, and part 1 of the [APAL forcing lemma](apal-checkerboard-forcing.md) fails. Take the squares $(i, j)$ with $i \in \mathbb Z$ and $j \in \mathbb N$. For $i \ge 0$ let them have the suits of the checkerboard, and let $(-1 - i, j)$ have the suit of $(i, j)$. Let the centres with $i \ge 0$ have one colour and form one edge class, and those with $i < 0$ another colour and another edge class. The formula with the prefix $K_eK_s$ holds at the centre of $(0, 0)$: the walks in $\mathrm{cyc}_{apa}$ stay in the columns $i \ge 0$, and the square $(-1, 0)$ has the suit $\heartsuit$ of $(0, 0)$, so the clause of $\mathrm{ck}_{apa}$ for the step to the left, which speaks of $\clubsuit$, holds trivially. But the centre of $(-1, 0)$ has another colour than every world in the edge class of the centre of $(0, 0)$.

For GAL and CAL the version read has $K_sK_eK_s$. The longer prefix begins with $K_e$. So if $CB_L$ holds at the root, it holds at every centre in the root's edge class, and the forcing lemmas can be applied at each of these centres. The shorter prefix does not give this. In the model just described, $CB_{ca}$ with the prefix $K_sK_eK_s$ holds at the centre of $(2, 0)$: this prefix reaches only squares with $i \ge 0$, where $\mathrm{local}$ and $\mathrm{cyc}_{ca}$ hold as on the checkerboard and the clause of $\mathrm{ck}_{ca}$ for the step from $(0, j)$ to the left is trivial again. But part 1 of the [CAL forcing lemma](cal-checkerboard-forcing.md) fails at the centre of $(0, 0)$, which lies in the same edge class.

**The last step of $c_{ca}$.** In the version read, $c_{ca}$ is $c_{apa}$ with $\Box$ replaced, so it ends with $K_e(u \to \hat K_s X)$. This does not make the walk return. If a joint announcement $K_s\psi_s \wedge K_e\psi_e$ is true at a centre $x$ and at some world of a square, then it is true at every centre of that square in the edge class of $x$, because the square agent knows $\psi_s$ in the whole square and the edge agent knows $\psi_e$ in the whole class. So when all centres form one edge class, a $u$-world at the end of the walk survives only together with the centre of its square, wherever the walk ends. For the same reason $\mathrm{ck}_{ca}$ holds: an announcement that deletes every $Y$-centre deletes the whole $Y$-squares.

For an example, let $a$ and $b$ be two reflections that generate the dihedral group of order $8$, so that $ab$ has order $4$. The squares are the eight elements $g$, with the right-hand neighbour $ga$ and the upper neighbour $gb$; the squares $1, a, ab, b$ have the suits $\heartsuit, \clubsuit, \diamondsuit, \spadesuit$, and $g(ab)^2$ has the suit of $g$. All centres have one colour and form one edge class. The walk right, up, left and down leads from $g$ to $g(ab)^2 \ne g$. Give each square a tile of its own, so that two edge colours agree only on facing sides. The whole reduction formula of the version read for CAL then holds in this model, but the eight tiles admit no valid $2 \times 2$ block, since $ab \ne ba$.

**The conjunct $\mathrm{ret}$.** The version read has no such condition. The formulas $c_{apa}(X)$ speak only of completed walks, so they hold trivially at a square from which no walk to the right, up and left can be continued by a step down. Without $\mathrm{ret}$ the reduction formula for APAL therefore has a model whose tiles admit no tiling. Take three copies $(i, g)$, $i \in \{0, 1, 2\}$, of each of the eight squares $g$ above, with the suit and the tile of $g$. Let $(f(i), ga)$ be the right-hand neighbour of $(i, g)$ and $(h(i), gb)$ its upper neighbour, where $f$ has the values $1, 2, 2$ and $h$ the values $2, 1, 1$ at $i = 0, 1, 2$. The edge agent confuses a left side with all right sides that face it, a lower side with all upper sides that face it, and all centres with each other.
- *No walk is completed.* After a step to the right the first coordinate is $1$ or $2$, after a further step up it is $1$, and after a further step to the left it is $0$. The lower side of a square $(0, g)$ faces no upper side, because $h$ does not take the value $0$. An announcement only removes worlds, so it completes no walk either. Hence every $c_{apa}(X)$ holds at every world.
- *The other conjuncts hold too.* The squares that have a left neighbour are those with $i \in \{1, 2\}$, and the same squares have a lower neighbour. Moreover $f$ and $h$ are constant on $\{1, 2\}$, with values other than at $0$. From this $\mathrm{local}$ follows by inspection. If the edge agent knows $\neg Y$ at a centre after an announcement, then no centre of suit $Y$ is left, so $\mathrm{ck}_{apa}$ holds. Facing sides have the same colour, so $T_\Gamma$ holds.

At the centre of $(0, 1)$, where $1$ is the identity of the group, the suit is $\heartsuit$. So the reduction formula without $\mathrm{ret}$ holds there, but its tile set consists of the eight tiles above, which admit no valid $2 \times 2$ block.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2):
  - §5.1, $c_{apa}$, $t_{apa}$ and equation (15), p. 22, which has the prefix $K_eK_s$ and no conjunct $\mathrm{ret}$;
  - §5.2, $c_{ga}$, $t_{ga}$ and equation (17), pp. 26–27, with the prefix $K_sK_eK_s$;
  - §5.3, $c_{ca}$ with another last step, $t_{ca}$ and equation (18), p. 31, with the prefix $K_sK_eK_s$;
  - $\mathrm{card}$, p. 22;
  - the hypotheses $\mathrm{SAT}_\Gamma \wedge \heartsuit$ and $CB_L$ of Lemmas 6.2 and 6.3, pp. 34 and 37.
