# General frames for normal polymodal logics

Let $S$ be a finite set of positive integers and $\mathcal L_S$ the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $S$. A *general frame* $(\mathbf W, P)$ for $\mathbf K_S$ is a [Kripke frame](kripke-frames-for-polymodal-logics.md) $\mathbf W = (W, (\prec_i)_{i \in S})$ for $\mathbf K_S$ together with a nonempty family $P$ of subsets of $W$ such that, for all $X, Y \in P$ and $i \in S$,

$$
W \setminus X \in P, \qquad X \cup Y \in P, \qquad \{w \in W : v \in X \text{ for every } v \in W \text{ with } w \prec_i v\} \in P.
$$

A *valuation for* $(\mathbf W, P)$ is a valuation $\theta$ for $\mathbf W$, as on [Kripke frames for normal polymodal logics](kripke-frames-for-polymodal-logics.md), such that $\theta(\alpha) \in P$ for every $\alpha \in \mathcal L_S$. A formula $\beta \in \mathcal L_S$ is *valid* on $(\mathbf W, P)$, written $(\mathbf W, P) \models \beta$, if $\theta(\beta) = W$ for every valuation $\theta$ for $(\mathbf W, P)$.

The page assumes that $S$ is finite.

## Remarks

The source states: "A *general frame* $(W, P)$ for $K_S$ consists of a Kripke frame $W$ together with a non-empty family $P \subseteq P(W)$ such that $X \in P \Rightarrow W - X \in P$, $X, Y \in P \Rightarrow X \cup Y \in P$, $X \in P \Rightarrow \{w \mid (\forall v)(w \prec_i v \Rightarrow v \in X)\} \in P$ $(i \in S)$. A valuation for $(W, P)$ is a valuation $\theta$ for $W$ such that $\theta(\alpha) \in P$ for each $\alpha \in \mathrm{Fla}_S$, and $(W, P) \models \beta$ if $\theta(\beta) = W$ for every such $\theta$." (Thomason, p. 342).

The page adds the assumption that $S$ is finite, as the signatures of the linked syntax are.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke frames for normal polymodal logics](kripke-frames-for-polymodal-logics.md)

## Proof depends on

None.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 342 (general frames, their valuations and validity).
