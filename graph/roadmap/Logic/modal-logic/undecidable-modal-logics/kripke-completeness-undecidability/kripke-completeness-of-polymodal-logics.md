# Kripke completeness of a finitely axiomatized normal polymodal logic

Let $S$ be a finite set of positive integers, $\mathcal L_S$ the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $S$, and $\beta \in \mathcal L_S$. Write $\mathbf K_S \oplus \{\beta\}$ for the least normal modal logic in the signature $S$ that contains $\beta$, as on that page; its members are its *theses*. The logic $\mathbf K_S \oplus \{\beta\}$ is *complete*, or *Kripke complete*, if for every formula $\alpha \in \mathcal L_S$, $\alpha$ is a thesis of $\mathbf K_S \oplus \{\beta\}$ if and only if $\alpha$ is [valid](kripke-frames-for-polymodal-logics.md) on every Kripke frame for $\mathbf K_S$ on which $\beta$ is valid. Otherwise $\mathbf K_S \oplus \{\beta\}$ is *incomplete*.

The page assumes that $S$ is finite.

## Remarks

The source states: "A normal modal logic is said to be *complete* if for each non-thesis $\alpha$ of the logic there is a Kripke frame for the logic on which $\alpha$ is not valid." (Thomason, p. 341), "If $\beta \in \mathrm{Fla}_S$, let $K_S(\beta)$ be the logic obtained from $K_S$ by adding $\beta$ as a new axiom; $K_S(\beta) \vdash \gamma$ means that $\gamma$ is a thesis of $K_S(\beta)$." (p. 341), and "It is easily seen (cf. [4]) that $\alpha$ is a thesis of $K_S(\beta)$ if and only if $\alpha$ is valid on every general frame on which $\beta$ is valid; $K_S(\beta)$ is *complete* if this remains true (for all $\alpha$) when “general frame” is replaced by “Kripke frame”." (p. 342).

The page adds the assumption that $S$ is finite, as the signatures of the linked syntax are.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke frames for normal polymodal logics](kripke-frames-for-polymodal-logics.md)

## Proof depends on

None.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 341 (completeness and the logics $K_S(\beta)$) and p. 342 (completeness of $K_S(\beta)$).
