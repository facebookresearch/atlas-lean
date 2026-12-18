# Shoenfield's effective family of essentially undecidable theories

Fix a computable uniform coding of finite first-order signatures, their sentences, and their translations, and represent each recursively enumerable theory by a uniform index specifying its finite signature together with an index of its recursively enumerable axiom set in the [standard enumeration of the recursively enumerable sets](../../../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md). For every index $i \in \mathbb{N}$ of a recursively enumerable set $W_i$ in that standard enumeration, one can effectively find a uniform index $j$ of a [consistent](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) recursively enumerable first-order theory $\mathsf{sh}(i)$ in a finite signature such that $W_i$ is not recursive (not [decidable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)) if and only if $\mathsf{sh}(i)$ is [essentially undecidable](../../essentially-undecidable-theory.md).

The statement covers all indices $i \in \mathbb{N}$, including indices of empty, finite or cofinite sets $W_i$.

## Depends on

- [Essentially undecidable theory](../../essentially-undecidable-theory.md)
- [Standard enumeration of the recursively enumerable sets](../../../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)
- [Consistent set of formulas](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Expansion

Visser (2024) cites this effective family $\mathsf{sh}(i)$ without proof in the proof of Theorem 41 (Section 7, p. 556), crediting J. R. Shoenfield (1958) (not read; unverified) and J. Murwanashyaka, F. Pakhomov and A. Visser (2024), Theorem 4.8 (not read; unverified). In the authors' open arXiv copy (Pakhomov, Murwanashyaka and Visser, arXiv:2207.08174v2, Section 4.3, pp. 8–9), Theorem 4.8 proves that the family $\mathsf{sch}(a)$ is Turing-persistent (which includes consistency, defined on p. 8) and has the same Turing degree as $W_a$, using Theorem 4.7 (p. 8). A good expansion reads a settled published proof of Shoenfield's construction (such as Theorems 4.7 and 4.8 of the companion paper) and links pages for each step.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 7, proof of Theorem 41, p. 556.
- F. Pakhomov, J. Murwanashyaka and A. Visser, "There are no minimal essentially undecidable theories", arXiv:2207.08174v2 (<https://arxiv.org/pdf/2207.08174v2>, August 2022); read in the arXiv v2 PDF, with its page numbers: Section 4.3, definition of Turing-persistence (p. 8) and Theorem 4.8 with its proof (p. 9), and Section 4.4, proof of Theorem 1.1 (p. 10).
- J. Murwanashyaka, F. Pakhomov and A. Visser, "There are no minimal essentially undecidable theories", *Journal of Logic and Computation* 34(6):1159–1171, 2024, <https://doi.org/10.1093/logcom/exad005>, Theorem 4.8 (not read; unverified); cited through Visser (2024), Section 7, p. 556.
- J. R. Shoenfield, "Degrees of formal systems 1", *The Journal of Symbolic Logic* 23(4):389–392, 1958 (not read; unverified); cited through Visser (2024), Section 7, p. 556.
