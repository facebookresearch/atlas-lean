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

The source states: "We define $\mathcal{ML}^n_{\mathrm{Diff}}$ using DL-style syntax: concepts in $\mathcal{ML}^n_{\mathrm{Diff}}$ are of the form $C ::= A \mid \neg C \mid (C \sqcap C) \mid \exists u.C \mid \exists^{\neq} u.C \mid \Diamond_i C$, where $i \in I$. Observe that the language has no terms and no roles apart from the universal role $u$. All constructs are interpreted as before, with the addition of $(\exists^{\neq} u.C)^{\mathcal I_w} = \bigl\{ d \in \Delta^w \mid C^{\mathcal I_w} \setminus \{ d \} \neq \emptyset \bigr\}$." (Section 4, p. 87).

The source's claims beyond the statement above. "We prove a strong link between non-rigid designators and the first-order one-variable modal logic enriched with the 'elsewhere' quantifier, $\mathcal{ML}^n_{\mathrm{Diff}}$, introduced and investigated in (Hampson and Kurucz 2012; Hampson and Kurucz 2015; Hampson 2016)." and "Note that our language contains existential quantification, which in (Hampson and Kurucz 2015) is introduced as an abbreviation for $C \sqcup \exists^{\neq} u.C$. In fact, $\mathcal{ML}^n_{\mathrm{Diff}}$ can be regarded as a basic first-order modal logic with counting because the counting quantifier $\exists^{=1} u.C$ ('there is exactly one $C$') with $(\exists^{=1} u.C)^{\mathcal I_w} = \bigl\{ d \in \Delta^w \mid |C^{\mathcal I_w}| = 1 \bigr\}$ is clearly logically equivalent to the $\mathcal{ML}^n_{\mathrm{Diff}}$-concept $\exists u.(C \sqcap \neg \exists^{\neq} u.C)$. Conversely, $\exists^{\neq} u.C$ is logically equivalent to $\exists u.C \sqcap (C \Rightarrow \neg \exists^{=1} u.C)$. So, one could replace $\exists^{\neq}$ by $\exists^{=1}$ in the definition $\mathcal{ML}^n_{\mathrm{Diff}}$ and obtain a logic with exactly the same expressive power." (Section 4, p. 87).

## Depends on

- [Modal free description logics with non-rigid designators](../modal-free-description-logics-with-non-rigid.md)

## Proof depends on

None.

## Sources

- A. Artale, R. Kontchakov, A. Mazzullo and F. Wolter, "Non-rigid designators in modal and temporal free description logics", in *Proceedings of the 21st International Conference on Principles of Knowledge Representation and Reasoning (KR 2024)*, 2024, pp. 82–93, doi:[10.24963/kr.2024/8](https://doi.org/10.24963/kr.2024/8); read in the proceedings PDF, whose page numbers are used: Section 4, p. 87. The extended version, [arXiv:2405.07656v2](https://arxiv.org/abs/2405.07656v2), has the same text on p. 6.
