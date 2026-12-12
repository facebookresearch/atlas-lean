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

- $\mathrm{cyc}_{apa}$ is the conjunction of $c_{apa}(X)$ over the four suits.
- $\mathrm{ck}_{apa}$ is the conjunction of $t_{apa}$ over the four suit triples.
- $CB_{apa} = K_eK_s(\mathrm{local} \wedge \mathrm{cyc}_{apa} \wedge \mathrm{ck}_{apa})$.

**GAL.** Let

$$
c_{ga}(X) = X \to [\{s\}]\, K_s(r \to K_e(\ell \to K_s(u \to K_e(d \to K_s(\ell \to K_e(r \to K_s(d \to \hat K_e(u \wedge \hat K_s X)))))))),
$$

$$
t_{ga}(X, Y, Z) = X \to [\{e\}]\, K_s\bigl((r \to K_e(\ell \to \hat K_s Y)) \wedge (u \to K_e(d \to \hat K_s Z)) \wedge (\ell \to K_e(r \to \hat K_s Y)) \wedge (d \to K_e(u \to \hat K_s Z))\bigr).
$$

- $\mathrm{cyc}_{ga}$ is the conjunction of $c_{ga}(X)$ over the four suits.
- $\mathrm{ck}_{ga}$ is the conjunction of $t_{ga}$ over the four suit triples.
- $CB_{ga} = K_sK_eK_s(\mathrm{local} \wedge \mathrm{cyc}_{ga} \wedge \mathrm{ck}_{ga})$.

**CAL.** The formulas $c_{ca}(X)$ and $t_{ca}(X, Y, Z)$ are $c_{apa}(X)$ and $t_{apa}(X, Y, Z)$ with each $\Box$ replaced by $[\langle\{s, e\}\rangle]$.
- $\mathrm{cyc}_{ca}$ and $\mathrm{ck}_{ca}$ are their conjunctions as above.
- $CB_{ca} = K_sK_eK_s(\mathrm{local} \wedge \mathrm{cyc}_{ca} \wedge \mathrm{ck}_{ca})$.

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

The formula $c_{ga}$ is the corrected one of the version read, which ends with $\hat K_e(u \wedge \hat K_s X)$.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2):
  - §5.1, $c_{apa}$, $t_{apa}$ and equation (15), p. 22;
  - §5.2, $c_{ga}$, $t_{ga}$ and equation (17), pp. 26–27;
  - §5.3, $c_{ca}$, $t_{ca}$ and equation (18), p. 31;
  - $\mathrm{card}$, p. 22;
  - the hypotheses $\mathrm{SAT}_\Gamma \wedge \heartsuit$ and $CB_L$ of Lemmas 6.2 and 6.3, pp. 34 and 37.
