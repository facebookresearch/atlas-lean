# The elsewhere quantifier expressed by a non-rigid nominal

Let $C$ be an [$\mathcal{ML}^n_{\mathrm{Diff}}$-concept](ml-diff-concepts.md), let $\exists^{\neq} u.B$ be a subconcept of $C$, and let $a_B$ be an individual name (no individual name occurs in $C$). Let $C^{\ddagger_B}$ be the result of replacing every occurrence of $\exists^{\neq} u.B$ in $C$ with

$$
\exists u.B \sqcap (\{a_B\} \Rightarrow \exists u.(\neg\{a_B\} \sqcap B)),
$$

a concept built with the constructors of $\mathcal{ML}^n_{\mathrm{Diff}}$ and the nominal $\{a_B\}$ of [modal free description logics](../modal-free-description-logics-with-non-rigid.md), whose extensions are given by the clauses of both. Then, for every interpretation $\mathfrak M$, with constant or with expanding domains, that satisfies the concept inclusion

$$
B \sqsubseteq \exists u.(\{a_B\} \sqcap B),
$$

$C^{\mathcal I_w} = (C^{\ddagger_B})^{\mathcal I_w}$ for every world $w$ of $\mathfrak M$.

## Remarks

The extended version states the lemma as Lemma 23 in the proof of Theorem 10, for a fresh nominal $a_B$ associated with $B$, with the concept inclusion above as the ontology $\mathcal O^{\mathsf{wt}}_B$ and only the one subconcept $\exists^{\neq} u.B$ replaced (Appendix C, pp. 19–20). Its definition of $C^{\ddagger_B}$ replaces the occurrences of $\exists^{\neq} u.B$ in a concept $D$ that the passage does not introduce; the page reads $D$ as $C$. The proceedings state the step in one sentence (Section 4, p. 88): item (2) is proved by carrying over to modal description logics Gargov and Goranko's (1993) observation that the difference modality and nominals can each be interpreted by means of the other, and they point to the equivalences by which $\exists^{\neq}$ and $\exists^{=1}$ have the same expressive power.

## Depends on

- [Concepts of the one-variable modal logic with the elsewhere quantifier](ml-diff-concepts.md)
- [Modal free description logics with non-rigid designators](../modal-free-description-logics-with-non-rigid.md)

## Proof depends on

None.

## Sources

- A. Artale, R. Kontchakov, A. Mazzullo and F. Wolter, "Non-rigid designators in modal and temporal free description logics", in *Proceedings of the 21st International Conference on Principles of Knowledge Representation and Reasoning (KR 2024)*, 2024, pp. 82–93, doi:[10.24963/kr.2024/8](https://doi.org/10.24963/kr.2024/8): Section 4, p. 88 (the proof idea of Theorem 10 (2)), read in the proceedings PDF; and its extended version, [arXiv:2405.07656v2](https://arxiv.org/abs/2405.07656v2), an unrefereed preprint, to which the proceedings refer for the proofs: Lemma 23 in the proof of Theorem 10 (2), Appendix C, pp. 19–20, proved there by extending the proof of Lemmas 4.2 and 4.3 of G. Gargov and V. Goranko, "Modal logic with names", *Journal of Philosophical Logic* 22(6), 1993, pp. 607–636, doi:[10.1007/BF01054038](https://doi.org/10.1007/BF01054038).
