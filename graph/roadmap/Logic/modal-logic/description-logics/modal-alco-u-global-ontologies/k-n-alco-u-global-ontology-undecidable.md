# Global-ontology satisfiability for modal ALCO with the universal role over Kⁿ frames is undecidable

For every $n \geq 1$, concept satisfiability under global ontology for $\mathsf K^n_{\mathcal{ALCO}_u}$ with constant domains is undecidable: no multi-stack machine decides, given an [$\mathcal{ML}^n_{\mathcal{ALCO}_u}$-concept](../modal-free-description-logics-with-non-rigid.md) $C$ and an $\mathcal{ML}^n_{\mathcal{ALCO}_u}$-ontology $\mathcal O$, whether $C$ is satisfied under $\mathcal O$ in some interpretation with constant domains based on a frame $(W, R_1, \ldots, R_n)$, that is, on a frame of $\mathsf K^n$. Interpretations are partial, as on that page: at each world an individual name may designate an element of the domain or none, and it may designate different elements at different worlds.

The page assumes that the concept names, role names and individual names are indexed by the natural numbers, that a pair $(C, \mathcal O)$ is written as a bitstring in which each name is given by its kind and the binary numeral of its index, and that these bitstrings are coded by natural numbers in the standard way; undecidable means that the set of codes of the pairs with answer yes is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "Theorem 14. Concept satisfiability under global ontology is undecidable with constant domains for $\mathsf{S5}^n_{\mathcal{ALCO}_u}$, with $n \geq 2$, and for $\mathsf K^n_{\mathcal{ALCO}_u}$ with $n \geq 1$." (Section 5, p. 89), where "the problem of $L_{\mathcal{DL}}$ concept satisfiability (under global ontology) is the problem of deciding $\mathcal C_L$-satisfiability of $\mathcal{ML}^n_{\mathcal{DL}}$-concepts (under global ontology, respectively), where $\mathcal C_L$ is the class of all frames validating $L$" and "$\mathsf K^n$: $\mathcal C_L$ is the class of all frames $(W, R_1, \ldots, R_n)$" (p. 88), and "In the sequel, we assume implicitly that interpretations do not satisfy the RDA, and explicitly write 'with the RDA' where necessary." (Section 3, p. 85). [Global-ontology satisfiability for modal ALCO with the universal role over S5ⁿ frames is undecidable](s5-n-alco-u-global-ontology-undecidable.md) states the first part of the theorem. The source does not say how inputs are written; the page adds the coding above.

## Depends on

- [Modal free description logics with non-rigid designators](../modal-free-description-logics-with-non-rigid.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Global-ontology satisfiability of ML_Diff over Kⁿ frames with constant domains is undecidable](ml-diff-global-ontology-undecidable-over-k-n.md)
- [Global-ontology satisfiability of ML_Diff reduces to modal ALCO with the universal role](ml-diff-reduces-to-modal-alco-u.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Artale, R. Kontchakov, A. Mazzullo and F. Wolter, "Non-rigid designators in modal and temporal free description logics", in *Proceedings of the 21st International Conference on Principles of Knowledge Representation and Reasoning (KR 2024)*, 2024, pp. 82–93, doi:[10.24963/kr.2024/8](https://doi.org/10.24963/kr.2024/8); read in the proceedings PDF, whose page numbers are used: Section 3, p. 85, and Theorem 14 with the paragraph before it, Section 5, pp. 88–89, which derives the case $\mathsf K^n$ from the undecidability of $\mathcal{ML}^n_{\mathrm{Diff}}$ and Theorem 10. The extended version, [arXiv:2405.07656v2](https://arxiv.org/abs/2405.07656v2), states the theorem with the same number on p. 8.
