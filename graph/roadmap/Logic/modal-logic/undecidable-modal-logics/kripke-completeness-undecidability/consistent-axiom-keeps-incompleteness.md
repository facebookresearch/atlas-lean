# A consistent axiom in the other modalities keeps a logic Kripke incomplete

Let $m \geq 3$, and for a set $S$ of positive integers let $\mathcal L_S$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $S$ and $\mathbf K_S \oplus \{\beta\}$ the least normal modal logic in the signature $S$ that contains $\beta \in \mathcal L_S$; write $\mathbf K_m$ for $\mathbf K_{\{1, \ldots, m\}}$. Let $\delta \in \mathcal L_{\{1, \ldots, m-1\}}$ and $\gamma \in \mathcal L_{\{m\}}$. If $\mathbf K_{m-1} \oplus \{\delta\}$ is consistent, that is, not equal to $\mathcal L_{\{1, \ldots, m-1\}}$, and $\mathbf K_{\{m\}} \oplus \{\gamma\}$ is [Kripke incomplete](kripke-completeness-of-polymodal-logics.md), then $\mathbf K_m \oplus \{\delta \wedge \gamma\}$ is Kripke incomplete.

## Remarks

The source states, in the proof of part (b) of its Theorem: "Conversely, if $n \notin C$, then $K_2(\beta \wedge \neg\alpha_n)$ is consistent. By the proposition $K_{m-1}(\beta \wedge \neg\alpha_n)$ is consistent and $K_m(\beta \wedge \neg\alpha_n \wedge \gamma)$ is a conservative extension of $K_{\{m\}}(\gamma)$. Then since $K_{\{m\}}(\gamma)$ is incomplete, so is $K_m(\beta \wedge \neg\alpha_n \wedge \gamma)$" (Thomason, p. 344), where "If $S \subseteq T$, then $K_T(\beta)$ is a *conservative extension* of $K_S(\gamma)$ if the theses of $K_S(\gamma)$ are exactly the formulas of $K_S$ which are theses of $K_T(\beta)$." (p. 342). The proposition's second assertion is [a consistent logic adds no theorems in an independent signature](../completeness-undecidability/conservative-extension-by-fusion.md).

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke completeness of a finitely axiomatized normal polymodal logic](kripke-completeness-of-polymodal-logics.md)

## Proof depends on

- [General frames determine a finitely axiomatized normal polymodal logic](general-frames-determine-the-logic.md)
- [A consistent logic adds no theorems in an independent signature](../completeness-undecidability/conservative-extension-by-fusion.md)

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 342 (conservative extensions and the Proposition) and p. 344 (the step in the proof of part (b) of the Theorem).
