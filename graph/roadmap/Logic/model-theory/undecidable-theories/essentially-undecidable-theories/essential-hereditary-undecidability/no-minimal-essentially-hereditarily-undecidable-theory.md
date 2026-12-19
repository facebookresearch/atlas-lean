# There is no interpretability-minimal essentially hereditarily undecidable theory

Let theories be [consistent](../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) recursively enumerable first-order theories of classical predicate logic in finite signatures (with axiom codes [recognizable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md), under a bijective computable coding of sentences by natural numbers). There is no minimal element with respect to the [interpretability](definitions-and-basic-properties/interpretability-of-first-order-theories.md) preorder $\lhd$ among consistent [essentially hereditarily undecidable](definitions-and-basic-properties/essentially-hereditarily-undecidable-theory.md) recursively enumerable theories: for every consistent essentially hereditarily undecidable recursively enumerable theory $U$, there exists a consistent essentially hereditarily undecidable recursively enumerable theory $V$ such that $V \lhd U$ and $U \not\lhd V$.

Consistency of $U$ and $V$ is included explicitly in the class of theories considered.

## Remarks

The source's claims beyond the statement above. Visser notes that the quick proof of Theorem 41 (Section 7, p. 555) is due to Fedor Pakhomov and is a minor adaptation of the proof of Theorem 1.1 in Section 4.4 of Murwanashyaka, Pakhomov and Visser (2024) (not read; unverified). Visser also notes after Theorem 44 (Section 7, p. 558) that Theorem 41 follows a second time from [effective avoidance](effective-avoidance-by-essentially-hereditarily-undecidable-theory.md) together with closure of essentially hereditarily undecidable theories under interpretability infima, and notes in Remark 15 (p. 558, crediting Yong Cheng 2022 (not read; unverified)) that Theorem 44 likewise yields that there is no interpretability-minimal theory that is both essentially hereditarily undecidable and effectively inseparable.

## Depends on

- [Essentially hereditarily undecidable theory](definitions-and-basic-properties/essentially-hereditarily-undecidable-theory.md)
- [Interpretability of first-order theories](definitions-and-basic-properties/interpretability-of-first-order-theories.md)
- [Consistent set of formulas](../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [The disjunction of two theories is their interpretability infimum](definitions-and-basic-properties/disjunction-is-interpretability-infimum.md)
- [Closure of essential hereditary undecidability under disjunction](definitions-and-basic-properties/disjunction-of-essentially-hereditarily-undecidable-theories.md)
- [Essential hereditary undecidability is upward closed under interpretability](definitions-and-basic-properties/essential-hereditary-undecidability-upward-closed-under-interpretability.md)
- [Finitely axiomatizable undecidable theories are hereditarily undecidable](definitions-and-basic-properties/finitely-axiomatizable-undecidable-theories-are-hereditarily-undecidable.md)
- [Recursive Boolean isomorphism preserves essential properties](boolean-isomorphism-and-inseparability/recursive-boolean-isomorphism-preserves-essential-properties.md)
- [Peretyat'kin's finitely axiomatized recursively Boolean isomorphic theory](boolean-isomorphism-and-inseparability/peretyat-kin-finitely-axiomatized-boolean-isomorphic-theory.md)
- [Shoenfield's effective family of essentially undecidable theories](boolean-isomorphism-and-inseparability/shoenfield-effective-family-of-theories.md)
- [Interpretability between recursively enumerable theories is a Σ⁰₃ predicate](boolean-isomorphism-and-inseparability/interpretability-of-re-theories-is-sigma03.md)
- [The index set of computable c.e. sets is Σ⁰₃-complete](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/recursiveness-index-set-is-sigma03-complete.md)
- [The hierarchy is closed under computable precomposition](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/comp-closure.md)
- [The arithmetical hierarchy is strict](../../../../../TheoryOfComputation/degrees-and-hierarchies/hierarchy-strict.md)

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 7, p. 555, Theorem 41 and its proof, p. 556, and Remark 15, p. 558.
- J. Murwanashyaka, F. Pakhomov and A. Visser, "There are no minimal essentially undecidable theories", *Journal of Logic and Computation* 34(6):1159–1171, 2024, <https://doi.org/10.1093/logcom/exad005>, Theorem 1.1 and Section 4.4 (not read; unverified); cited through Visser (2024), Section 7, p. 555.
- H. Rogers Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, New York, 1967, Chapter 14, Theorem XVI (not read; unverified); cited through Visser (2024), Section 7, p. 556.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, Berlin, 2016, Corollary 4.3.6 (not read; unverified); cited through Visser (2024), Section 7, p. 556.
- Y. Cheng, "There are no minimal effective inseparable theories", arXiv:2211.06190, 2022 (not read; unverified); cited through Visser (2024), Section 7, Remark 15, p. 558.
