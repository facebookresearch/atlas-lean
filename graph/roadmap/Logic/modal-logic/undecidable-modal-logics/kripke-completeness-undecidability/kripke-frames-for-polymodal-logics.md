# Kripke frames for normal polymodal logics

Let $S$ be a finite set of positive integers, and let $\mathcal L_S$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $S$: they are built from the propositional variables $p_0, p_1, \ldots$ by $\neg$, $\vee$ and the boxes $\Box_i$ for $i \in S$. A *Kripke frame* $\mathbf W = (W, (\prec_i)_{i \in S})$ for $\mathbf K_S$ is a nonempty set $W$ together with a binary relation $\prec_i$ on $W$ for each $i \in S$. A *valuation* for $\mathbf W$ is a map $\theta$ that assigns to each formula $\alpha \in \mathcal L_S$ a subset $\theta(\alpha) \subseteq W$ such that, for all $\alpha, \beta \in \mathcal L_S$ and $i \in S$,

$$
\theta(\neg\alpha) = W \setminus \theta(\alpha), \qquad \theta(\alpha \vee \beta) = \theta(\alpha) \cup \theta(\beta),
$$

$$
\theta(\Box_i \alpha) = \{w \in W : v \in \theta(\alpha) \text{ for every } v \in W \text{ with } w \prec_i v\}.
$$

A formula $\beta \in \mathcal L_S$ is *valid* on $\mathbf W$, written $\mathbf W \models \beta$, if $\theta(\beta) = W$ for every valuation $\theta$ for $\mathbf W$.

The page assumes that $S$ is finite.

## Remarks

The source states: "We shall consider logics with several necessity operators: if $S \subseteq N = \{1, 2, \ldots\}$ let $K_S$ be the logic whose language has $\neg$, $\vee$, and distinct unary operators $\Box_i$ for $i \in S$, and which has the axioms and rules of $K$ for each $\Box_i$." (Thomason, p. 341), "Let $\mathrm{Fla}_S$ be the set of all formulas of $K_S$." (p. 341), and "A *Kripke frame* $W$ for $K_S$ consists of a non-empty set $W$ together with binary relations $\prec_i$ $(i \in S)$ on $W$. The relation $W \models \beta$ ($\beta$ is *valid on* $W$) is defined as follows: a *valuation* $\theta$ assigns to each $\alpha \in \mathrm{Fla}_S$ a subset $\theta(\alpha)$ of $W$ subject to the conditions $\theta(\neg\alpha) = W - \theta(\alpha)$, $\theta(\alpha \vee \beta) = \theta(\alpha) \cup \theta(\beta)$, $\theta(\Box_i\alpha) = \{w \mid (\forall v)(w \prec_i v \Rightarrow v \in \theta(\alpha))\}$, and $W \models \beta$ if $\theta(\beta) = W$ for every valuation $\theta$." (p. 341).

The page adds the assumption that $S$ is finite, as the signatures of the linked syntax are.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)

## Proof depends on

None.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 341 (the logics $K_S$, Kripke frames, valuations and validity).
