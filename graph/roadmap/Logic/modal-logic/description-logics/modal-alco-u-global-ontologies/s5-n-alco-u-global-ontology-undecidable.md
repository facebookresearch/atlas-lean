# Global-ontology satisfiability for modal ALCO with the universal role over S5ⁿ frames is undecidable

For every $n \geq 2$, concept satisfiability under global ontology for $\mathsf{S5}^n_{\mathcal{ALCO}_u}$ with constant domains is undecidable: no multi-stack machine decides, given an [$\mathcal{ML}^n_{\mathcal{ALCO}_u}$-concept](../modal-free-description-logics-with-non-rigid.md) $C$ and an $\mathcal{ML}^n_{\mathcal{ALCO}_u}$-ontology $\mathcal O$, whether $C$ is satisfied under $\mathcal O$ in some interpretation with constant domains based on a frame $(W, R_1, \ldots, R_n)$ whose relations $R_1, \ldots, R_n$ are equivalence relations, that is, on a frame of $\mathsf{S5}^n$. Interpretations are partial, as on that page: at each world an individual name may designate an element of the domain or none, and it may designate different elements at different worlds.

The page assumes that the concept names, role names and individual names are indexed by the natural numbers, that a pair $(C, \mathcal O)$ is written as a bitstring in which each name is given by its kind and the binary numeral of its index, and that these bitstrings are coded by natural numbers in the standard way; undecidable means that the set of codes of the pairs with answer yes is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "Theorem 14. Concept satisfiability under global ontology is undecidable with constant domains for $\mathsf{S5}^n_{\mathcal{ALCO}_u}$, with $n \geq 2$, and for $\mathsf K^n_{\mathcal{ALCO}_u}$ with $n \geq 1$." (Section 5, p. 89), where "$\mathsf{S5}^n$: $\mathcal C_L$ is the class of all frames $(W, R_1, \ldots, R_n)$ such that the $R_i$ are equivalence relations" (p. 88), and "In the sequel, we assume implicitly that interpretations do not satisfy the RDA, and explicitly write 'with the RDA' where necessary." (Section 3, p. 85). [Global-ontology satisfiability for modal ALCO with the universal role over Kⁿ frames is undecidable](k-n-alco-u-global-ontology-undecidable.md) states the second part of the theorem. The source does not say how inputs are written; the page adds the coding above.

The source's claims beyond the statement above. "With ontologies, however, concept satisfiability becomes undecidable under constant domains. While for $\mathsf{S5}^n$ (because of symmetric accessibility relations) constant domains coincide with expanding domains, for $\mathsf K^n$ decidability under expanding domains remains open with ontologies." (Section 1, p. 83).

## Depends on

- [Modal free description logics with non-rigid designators](../modal-free-description-logics-with-non-rigid.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Global-ontology satisfiability of ML_Diff reduces to modal ALCO with the universal role](ml-diff-reduces-to-modal-alco-u.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source's whole argument for this case is "The result for $\mathsf{S5}^n$ with $n \geq 2$ can be obtained in a similar way, see, e.g., (Gabbay et al. 2003)." (Section 5, p. 89), after it derives the case $\mathsf K^n$ from the undecidability of $\mathcal{ML}^n_{\mathrm{Diff}}$ over $\mathsf K^n$ frames and Theorem 10 (2). It names no result or page of the cited monograph, D. M. Gabbay, A. Kurucz, F. Wolter and M. Zakharyaschev, *Many-dimensional modal logics: theory and applications*, Studies in Logic and the Foundations of Mathematics 148, Elsevier, 2003. The missing prerequisite is a settled statement that, for every $n \geq 2$, satisfiability of [$\mathcal{ML}^n_{\mathrm{Diff}}$-concepts](ml-diff-concepts.md) under global ontology over the frames whose $n$ relations are equivalence relations, with constant domains, is undecidable, or another reduction of an undecidable problem to the problem above. With such a page, the [reduction of Theorem 10 (2)](ml-diff-reduces-to-modal-alco-u.md) and the transfer of decidability give the statement, as for [the case Kⁿ](k-n-alco-u-global-ontology-undecidable.md).

## Sources

- A. Artale, R. Kontchakov, A. Mazzullo and F. Wolter, "Non-rigid designators in modal and temporal free description logics", in *Proceedings of the 21st International Conference on Principles of Knowledge Representation and Reasoning (KR 2024)*, 2024, pp. 82–93, doi:[10.24963/kr.2024/8](https://doi.org/10.24963/kr.2024/8); read in the proceedings PDF, whose page numbers are used: Section 1, p. 83, Section 3, p. 85, and Theorem 14 with the paragraph before it, Section 5, pp. 88–89. The extended version, [arXiv:2405.07656v2](https://arxiv.org/abs/2405.07656v2), states the theorem with the same number on p. 8 and has no further proof.
