# Global-ontology satisfiability for modal ALCO with the universal role over S5ⁿ frames is undecidable

For every $n \geq 2$, concept satisfiability under global ontology for $\mathsf{S5}^n_{\mathcal{ALCO}_u}$ with constant domains is undecidable: no multi-stack machine decides, given an [$\mathcal{ML}^n_{\mathcal{ALCO}_u}$-concept](../modal-free-description-logics-with-non-rigid.md) $C$ and an $\mathcal{ML}^n_{\mathcal{ALCO}_u}$-ontology $\mathcal O$, whether $C$ is satisfied under $\mathcal O$ in some interpretation with constant domains based on a frame $(W, R_1, \ldots, R_n)$ whose relations $R_1, \ldots, R_n$ are equivalence relations, that is, on a frame of $\mathsf{S5}^n$. Interpretations are partial, as on that page: at each world an individual name may designate an element of the domain or none, and it may designate different elements at different worlds.

The page assumes that the concept names, role names and individual names are indexed by the natural numbers, that a pair $(C, \mathcal O)$ is written as a bitstring in which each name is given by its kind and the binary numeral of its index, and that these bitstrings are coded by natural numbers in the standard way; undecidable means that the set of codes of the pairs with answer yes is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states, as Theorem 14 (Section 5, p. 89), that, with constant domains, concept satisfiability under global ontology is undecidable for $\mathsf{S5}^n_{\mathcal{ALCO}_u}$ with $n \geq 2$ and for $\mathsf K^n_{\mathcal{ALCO}_u}$ with $n \geq 1$. For $L = \mathsf{S5}^n$, the class $\mathcal C_L$ of frames on which the problem is posed consists of the frames $(W, R_1, \ldots, R_n)$ whose relations $R_i$ are all equivalence relations (p. 88); interpretations are taken not to satisfy the RDA unless the text says otherwise (Section 3, p. 85). [Global-ontology satisfiability for modal ALCO with the universal role over Kⁿ frames is undecidable](k-n-alco-u-global-ontology-satisfiability-undecidable.md) states the second part of the theorem. The source does not say how inputs are written; the page adds the coding above.

The source's claims beyond the statement above. The source's introduction says that, once ontologies are allowed, constant domains make concept satisfiability undecidable; that the symmetry of the accessibility relations makes constant and expanding domains coincide for $\mathsf{S5}^n$; and that for $\mathsf K^n$ with ontologies it is open whether the problem is decidable under expanding domains (Section 1, p. 83).

The source's whole argument for this case is one sentence, after it derives the case $\mathsf K^n$ from the undecidability of $\mathcal{ML}^n_{\mathrm{Diff}}$ over $\mathsf K^n$ frames and Theorem 10 (2): the result for $\mathsf{S5}^n$ with $n \geq 2$ can be obtained similarly, with Gabbay et al. (2003) given as one reference (Section 5, p. 89). It names no result or page of the cited monograph, D. M. Gabbay, A. Kurucz, F. Wolter and M. Zakharyaschev, *Many-dimensional modal logics: theory and applications*, Studies in Logic and the Foundations of Mathematics 148, Elsevier, 2003.

## Depends on

- [Modal free description logics with non-rigid designators](../modal-free-description-logics-with-non-rigid.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Concepts of the one-variable modal logic with the elsewhere quantifier](ml-diff-concepts.md)
- [Global-ontology satisfiability of ML_Diff over Kⁿ frames with constant domains is undecidable](ml-diff-global-ontology-undecidable-over-k-n.md)
- [Global-ontology satisfiability of ML_Diff reduces to modal ALCO with the universal role](ml-diff-reduces-to-modal-alco-u.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [Polynomial-time maps run on unencoded bit lists](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/raw-computable.md)
- [Coded configurations of a multi-stack machine](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/coded-cfg.md)
- [The coded step on optional configurations](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/opt-step-c.md)
- [The initial stacks have only relevant symbols](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/relevant-init-list.md)
- [The coded run simulates the machine's run](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/opt-step-c-iterate.md)
- [Configurations before a reached one are running](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/running-before-halt.md)
- [Running a primitive recursive machine is partial recursive](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/partrec-run.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Artale, R. Kontchakov, A. Mazzullo and F. Wolter, "Non-rigid designators in modal and temporal free description logics", in *Proceedings of the 21st International Conference on Principles of Knowledge Representation and Reasoning (KR 2024)*, 2024, pp. 82–93, doi:[10.24963/kr.2024/8](https://doi.org/10.24963/kr.2024/8); read in the proceedings PDF, whose page numbers are used: Section 1, p. 83, Section 3, p. 85, and Theorem 14 with the paragraph before it, Section 5, pp. 88–89. The extended version, [arXiv:2405.07656v2](https://arxiv.org/abs/2405.07656v2), states the theorem with the same number on p. 8 and has no further proof.
