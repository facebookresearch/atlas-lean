# Translation of bimodal formulas into branching-time ALC concepts

Fix a rigid role name $r$ and an injection $p \mapsto C_p$ from the countably infinite set $\mathrm{PROP}$ of propositional variables to the countably infinite set of concept names of [branching-time ALC](../ctl-dl-concept.md). Consider bimodal formulas built from propositional variables $p \in \mathrm{PROP}$, $\top$, negation $\neg$, conjunction $\wedge$, and two box modalities $\Box_1$ and $\Box_2$ (as on [Products and commutators of modal logics](../../../undecidable-modal-logics/products-of-modal-logics/products-and-commutators-of-modal-logics.md), written with horizontal and vertical boxes in Gutiérrez-Basulto, Jung and Schneider).

The *non-strict translation* maps each bimodal formula $\varphi$ inductively to a concept $C_\varphi$ of $\mathrm{CTL}_{\mathcal{ALC}}^{\mathsf{EF},\mathsf{AG}}$ using at most the rigid role $r$ and no other role:

- $C_p$ is the assigned concept name for $p \in \mathrm{PROP}$;
- $C_\top = \top$;
- $C_{\neg\vartheta} = \neg C_\vartheta$;
- $C_{\vartheta_1 \wedge \vartheta_2} = C_{\vartheta_1} \sqcap C_{\vartheta_2}$;
- $C_{\Box_1 \vartheta} = \mathsf{AG}\,C_\vartheta$;
- $C_{\Box_2 \vartheta} = \forall r. C_\vartheta$.

For the strict fragment $\mathrm{CTL}_{\mathcal{ALC}}^{\mathsf{EF}^{<},\mathsf{AG}^{<}}$, the source uses the same translation (Appendix A, p. 13); in that fragment, whose universal temporal operator is $\mathsf{AG}^{<}$, this *strict translation* maps each bimodal formula $\varphi$ inductively to a concept $C_\varphi^{<}$ using at most the rigid role $r$ and no other role:

- $C_p^{<} = C_p$ for $p \in \mathrm{PROP}$;
- $C_\top^{<} = \top$;
- $C_{\neg\vartheta}^{<} = \neg C_\vartheta^{<}$;
- $C_{\vartheta_1 \wedge \vartheta_2}^{<} = C_{\vartheta_1}^{<} \sqcap C_{\vartheta_2}^{<}$;
- $C_{\Box_1 \vartheta}^{<} = \mathsf{AG}^{<}\,C_\vartheta^{<}$;
- $C_{\Box_2 \vartheta}^{<} = \forall r. C_\vartheta^{<}$.

Here $\forall r. D = \neg\exists r.\neg D$, and $\mathsf{AG}, \mathsf{AG}^{<}$ denote the source's universal temporal operators $\mathsf{A}\Box, \mathsf{A}\Box^{<}$ as on [Concepts of branching-time ALC and EL](../ctl-dl-concept.md).

## Depends on

- [Concepts of branching-time ALC and EL](../ctl-dl-concept.md)
- [Products and commutators of modal logics](../../../undecidable-modal-logics/products-of-modal-logics/products-and-commutators-of-modal-logics.md)

## Proof depends on

None.

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, "Lightweight Description Logics and Branching Time: A Troublesome Marriage", *Proceedings of the Fourteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2014)*, AAAI Press, 2014, pp. 278-287, [proceedings PDF](https://cdn.aaai.org/ocs/7802/7802-36876-1-PB.pdf); read with the [authors' long version](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), 27 pp.: Appendix A, p. 11 (bimodal formula grammar), p. 12 (proof of Theorem 2, inductive definition of $C_\varphi$) and p. 13 (the strict case uses the same reduction).
