# Kripke completeness of a finitely axiomatized normal polymodal logic

Let $S$ be a finite set of positive integers, $\mathcal L_S$ the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $S$, and $\beta \in \mathcal L_S$. Write $\mathbf K_S \oplus \{\beta\}$ for the least normal modal logic in the signature $S$ that contains $\beta$, as on that page; its members are its *theses*. The logic $\mathbf K_S \oplus \{\beta\}$ is *complete*, or *Kripke complete*, if for every formula $\alpha \in \mathcal L_S$, $\alpha$ is a thesis of $\mathbf K_S \oplus \{\beta\}$ exactly when $\alpha$ is [valid](kripke-frames-for-polymodal-logics.md) on each Kripke frame for $\mathbf K_S$ on which $\beta$ is valid. Otherwise $\mathbf K_S \oplus \{\beta\}$ is *incomplete*.

The page assumes that $S$ is finite.

## Remarks

The source's claims beyond the statement above. The source first defines completeness for any normal modal logic: every formula that is not a thesis of the logic fails to be valid on some Kripke frame for the logic (Thomason, p. 341). For $\mathbf K_S \oplus \{\beta\}$ it then takes the characterization of [general frames determine a finitely axiomatized normal polymodal logic](general-frames-determine-the-logic.md) with general frames replaced by Kripke frames (p. 342).

The page adds the assumption that $S$ is finite, as the signatures of the linked syntax are.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke frames for normal polymodal logics](kripke-frames-for-polymodal-logics.md)

## Proof depends on

None.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 341 (completeness and the logics $K_S(\beta)$) and p. 342 (completeness of $K_S(\beta)$).
