# Essential undecidability characterized by interpretation

Essential undecidability of a first-order theory is defined through its consistent extensions in the same language. This page asks whether that definition can be restated in terms of all consistent theories, in any language, that interpret the theory.

**Setting.** Theories are one-sorted first-order theories in a finite signature, each given by a recursively enumerable set of axioms; a theory is identified with its set of theorems. A theory is *decidable* when some algorithm decides, for every sentence of its language, whether that sentence is a theorem of the theory, and *undecidable* otherwise. A theory is *consistent* when it does not prove a contradiction. An *extension* of $U$ in the same language is a theory in the language of $U$ that proves every theorem of $U$. A first-order theory $U$ is *essentially undecidable* if every consistent extension of $U$ in the same language is undecidable. $V \rhd U$ means that $V$ interprets $U$: there is a translation of the language of $U$ into that of $V$ under which every theorem of $U$ becomes a theorem of $V$. Interpretation is taken in its most inclusive sense (piecewise, multidimensional, relativized, not necessarily identity-preserving, with parameters); the source notes that its main result is not sensitive to these details (Section 2).

**Theorem.** $U$ is essentially undecidable iff every consistent theory $V$ with $V \rhd U$ is undecidable.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Consistent set of formulas](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Section 2: salient examples of essentially undecidable theories are [Robinson's theory R](robinson-s-theory-r/robinson-s-theory-r-is-essentially-undecidable.md) and [Robinson arithmetic Q](robinson-arithmetic-q-is-essentially-undecidable.md).

## Sources

- J. Murwanashyaka, F. Pakhomov and A. Visser, "There are no minimal essentially undecidable theories", *Journal of Logic and Computation* 34(6):1159–1171, 2024, doi:10.1093/logcom/exad005; read as arXiv:2207.08174v2, <https://arxiv.org/abs/2207.08174v2>: Section 2 (the definitions of essential undecidability and interpretability, Theorem 2.1, and the examples R and Q).
