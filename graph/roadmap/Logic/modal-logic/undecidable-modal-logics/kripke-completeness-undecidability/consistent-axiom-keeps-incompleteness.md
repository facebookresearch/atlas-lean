# A consistent axiom in the other modalities keeps a logic Kripke incomplete

Let $m \geq 3$, and for a set $S$ of positive integers let $\mathcal L_S$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $S$ and $\mathbf K_S \oplus \{\beta\}$ the least normal modal logic in the signature $S$ that contains $\beta \in \mathcal L_S$; write $\mathbf K_m$ for $\mathbf K_{\{1, \ldots, m\}}$. Let $\delta \in \mathcal L_{\{1, \ldots, m-1\}}$ and $\gamma \in \mathcal L_{\{m\}}$. If $\mathbf K_{m-1} \oplus \{\delta\}$ is consistent, that is, not equal to $\mathcal L_{\{1, \ldots, m-1\}}$, and $\mathbf K_{\{m\}} \oplus \{\gamma\}$ is [Kripke incomplete](kripke-completeness-of-polymodal-logics.md), then $\mathbf K_m \oplus \{\delta \wedge \gamma\}$ is Kripke incomplete.

## Remarks

The source's claims beyond the statement above. The source draws this conclusion for $\delta = \beta \wedge \neg\alpha_n$ in its proof of part (b) of the Theorem, in the case $n \notin C$ (Thomason, p. 344): $\mathbf K_2 \oplus \{\beta \wedge \neg\alpha_n\}$ is then consistent, so its Proposition makes $\mathbf K_{m-1} \oplus \{\beta \wedge \neg\alpha_n\}$ consistent and $\mathbf K_m \oplus \{\beta \wedge \neg\alpha_n \wedge \gamma\}$ conservative over $\mathbf K_{\{m\}} \oplus \{\gamma\}$, and the incompleteness of $\mathbf K_{\{m\}} \oplus \{\gamma\}$ passes to $\mathbf K_m \oplus \{\beta \wedge \neg\alpha_n \wedge \gamma\}$. For $S \subseteq T$, the source calls $\mathbf K_T \oplus \{\beta\}$ a *conservative extension* of $\mathbf K_S \oplus \{\gamma\}$ when the formulas of $\mathcal L_S$ that are theses of $\mathbf K_T \oplus \{\beta\}$ are precisely the theses of $\mathbf K_S \oplus \{\gamma\}$ (p. 342). The Proposition's second assertion is [a consistent logic adds no theorems in an independent signature](../completeness-undecidability/conservative-extension-by-fusion.md).

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke completeness of a finitely axiomatized normal polymodal logic](kripke-completeness-of-polymodal-logics.md)

## Proof depends on

- [General frames determine a finitely axiomatized normal polymodal logic](general-frames-determine-the-logic.md)
- [A consistent logic adds no theorems in an independent signature](../completeness-undecidability/conservative-extension-by-fusion.md)

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 342 (conservative extensions and the Proposition) and p. 344 (the step in the proof of part (b) of the Theorem).
