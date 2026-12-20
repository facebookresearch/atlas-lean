# Concepts of the one-variable modal logic with the elsewhere quantifier

Let $\mathsf{N_C}$ be the countably infinite set of concept names and $I = \{1, \ldots, n\}$, $n \geq 1$, the set of modalities of [modal free description logics](../modal-free-description-logics-with-non-rigid.md). The concepts of $\mathcal{ML}^n_{\mathrm{Diff}}$ are given by

$$
C ::= A \mid \neg C \mid (C \sqcap C) \mid \exists u.C \mid \exists^{\neq} u.C \mid \Diamond_i C,
$$

where $A \in \mathsf{N_C}$, $u$ is the universal role and $i \in I$. The language has no individual names, no definite descriptions and no role names; $\top$, $\bot$, $\sqcup$, $\Rightarrow$, $\forall u$ and $\Box_i$ are the usual abbreviations. An $\mathcal{ML}^n_{\mathrm{Diff}}$-concept is interpreted in the interpretations $\mathfrak M = (\mathfrak F, \Delta, \mathcal I)$ of modal free description logics, with constant or with expanding domains, by the clauses given there for concept names, $\neg$, $\sqcap$, $\exists u$ and $\Diamond_i$, and by

$$
(\exists^{\neq} u.C)^{\mathcal I_w} = \{\, d \in \Delta^w \mid C^{\mathcal I_w} \setminus \{d\} \neq \emptyset \,\}
$$

at each world $w$: an element belongs to $\exists^{\neq} u.C$ at $w$ when some element other than itself belongs to $C$ at $w$. Concept inclusions $C \sqsubseteq D$ between $\mathcal{ML}^n_{\mathrm{Diff}}$-concepts, $\mathcal{ML}^n_{\mathrm{Diff}}$-ontologies (finite sets of such concept inclusions), and their satisfaction in an interpretation, as well as satisfaction of a concept in an interpretation under an ontology, are defined as for modal free description logics.

## Remarks

The source's claims beyond the statement above. The source says that it proves a close connection between non-rigid designators and $\mathcal{ML}^n_{\mathrm{Diff}}$, the first-order one-variable modal logic with the elsewhere quantifier, which Hampson and Kurucz (2012, 2015) and Hampson (2016) introduced and studied. It notes that its language contains existential quantification, which Hampson and Kurucz (2015) introduce as an abbreviation of $C \sqcup \exists^{\neq} u.C$, and that $\mathcal{ML}^n_{\mathrm{Diff}}$ can be regarded as first-order modal logic with counting in its most basic form: the counting quantifier $\exists^{=1} u.C$, which holds when exactly one element is in $C$, with $(\exists^{=1} u.C)^{\mathcal I_w} = \bigl\{ d \in \Delta^w \mid |C^{\mathcal I_w}| = 1 \bigr\}$, is logically equivalent to the $\mathcal{ML}^n_{\mathrm{Diff}}$-concept $\exists u.(C \sqcap \neg \exists^{\neq} u.C)$, while $\exists^{\neq} u.C$ in turn has the same meaning as $\exists u.C \sqcap (C \Rightarrow \neg \exists^{=1} u.C)$; hence replacing $\exists^{\neq}$ by $\exists^{=1}$ in the definition of $\mathcal{ML}^n_{\mathrm{Diff}}$ gives a logic with the same expressive power (Section 4, p. 87).

## Depends on

- [Modal free description logics with non-rigid designators](../modal-free-description-logics-with-non-rigid.md)

## Proof depends on

None.

## Sources

- A. Artale, R. Kontchakov, A. Mazzullo and F. Wolter, "Non-rigid designators in modal and temporal free description logics", in *Proceedings of the 21st International Conference on Principles of Knowledge Representation and Reasoning (KR 2024)*, 2024, pp. 82–93, doi:[10.24963/kr.2024/8](https://doi.org/10.24963/kr.2024/8); read in the proceedings PDF, whose page numbers are used: Section 4, p. 87. The extended version, [arXiv:2405.07656v2](https://arxiv.org/abs/2405.07656v2), has the same text on p. 6.
