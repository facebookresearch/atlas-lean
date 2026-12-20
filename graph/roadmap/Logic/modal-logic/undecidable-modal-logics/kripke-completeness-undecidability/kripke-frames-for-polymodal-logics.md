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

The page adds the assumption that $S$ is finite, as the signatures of the linked syntax are.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)

## Proof depends on

None.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 341 (the logics $K_S$, Kripke frames, valuations and validity).
