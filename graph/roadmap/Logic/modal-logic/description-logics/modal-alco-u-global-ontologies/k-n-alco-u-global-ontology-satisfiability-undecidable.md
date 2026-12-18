# Global-ontology satisfiability for modal ALCO with the universal role over Kⁿ frames is undecidable

For every $n \geq 1$, concept satisfiability under global ontology for $\mathsf{K}^n_{\mathcal{ALCO}_u}$ with constant domains is undecidable: no multi-stack machine decides, given an [$\mathcal{ML}^n_{\mathcal{ALCO}_u}$-concept](../modal-free-description-logics-with-non-rigid.md) $C$ and an $\mathcal{ML}^n_{\mathcal{ALCO}_u}$-ontology $\mathcal{O}$, whether $C$ is satisfied under $\mathcal{O}$ in some interpretation with constant domains based on a frame $(W, R_1, \ldots, R_n)$, that is, on a frame of $\mathsf{K}^n$. Interpretations are partial, as on that page: at each world an individual name may designate an element of the domain or none, and it may designate different elements at different worlds.

The page assumes that the concept names, role names and individual names are indexed by the natural numbers, that a pair $(C, \mathcal{O})$ is written as a bitstring in which each name is given by its kind and the binary numeral of its index, and that these bitstrings are coded by natural numbers through a standard primitive recursive encoding with a primitive recursive partial left inverse; undecidable means that the set of natural-number codes of the pairs with answer yes (excluding natural numbers that code no valid pair) is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states, as Theorem 14 (Section 5, p. 89), that, with constant domains, concept satisfiability under global ontology is undecidable for $\mathsf{S5}^n_{\mathcal{ALCO}_u}$ with $n \geq 2$ and for $\mathsf{K}^n_{\mathcal{ALCO}_u}$ with $n \geq 1$. In its notation, $L_{\mathcal{DL}}$ concept satisfiability under global ontology is $\mathcal{C}_L$-satisfiability of $\mathcal{ML}^n_{\mathcal{DL}}$-concepts under global ontology, where $\mathcal{C}_L$ is the class of the frames that validate $L$, and for $L = \mathsf{K}^n$ this is the class of all frames $(W, R_1, \ldots, R_n)$ (Section 5, p. 88); interpretations are taken not to satisfy the RDA unless the text says otherwise (Section 3, p. 85). [Global-ontology satisfiability for modal ALCO with the universal role over S5ⁿ frames is undecidable](s5-n-alco-u-global-ontology-undecidable.md) states the first part of the theorem. The source does not say how inputs are written; the page adds the coding above.

## Depends on

- [Modal free description logics with non-rigid designators](../modal-free-description-logics-with-non-rigid.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Global-ontology satisfiability of ML_Diff over Kⁿ frames with constant domains is undecidable](ml-diff-global-ontology-undecidable-over-k-n.md)
- [Global-ontology satisfiability of ML_Diff reduces to modal ALCO with the universal role](ml-diff-reduces-to-modal-alco-u.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Artale, R. Kontchakov, A. Mazzullo and F. Wolter, "Non-Rigid Designators in Modal and Temporal Free Description Logics", in *Proceedings of the 21st International Conference on Principles of Knowledge Representation and Reasoning (KR 2024)*, 2024, pp. 82–93, doi:[10.24963/kr.2024/8](https://doi.org/10.24963/kr.2024/8), PDF at <https://proceedings.kr.org/2024/8/kr2024-0008-artale-et-al.pdf>: Section 3, p. 85 (concept satisfiability under global ontology and non-RDA convention); Section 4, pp. 87–88 (Theorem 10 and transfer of undecidability results); Section 5, pp. 88–89 (frame class $\mathcal{C}_{\mathsf{K}^n}$, Theorem 14, and the paragraph before it deriving the case $\mathsf{K}^n$ from the undecidability of $\mathcal{ML}^n_{\mathrm{Diff}}$ and Theorem 10). The extended version, [arXiv:2405.07656v2](https://arxiv.org/abs/2405.07656v2), has Theorem 10 on p. 6 (transfer remark on p. 7) and Theorem 14 on p. 8 (frame class $\mathcal{C}_{\mathsf{K}^n}$ on p. 7).
