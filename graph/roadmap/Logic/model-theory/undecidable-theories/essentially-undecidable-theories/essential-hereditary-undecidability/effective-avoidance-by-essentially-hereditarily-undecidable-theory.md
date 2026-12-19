# Effective avoidance of an essentially undecidable theory by an essentially hereditarily undecidable theory

Fix a computable uniform coding of finite first-order signatures, their sentences, and their translations, and represent each recursively enumerable theory by a uniform index specifying its finite signature together with an index of its recursively enumerable axiom set in the [standard enumeration of the recursively enumerable sets](../../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md). Let $U$ be a [consistent](../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) recursively enumerable first-order theory in a finite signature, given by such a uniform index, that is [essentially undecidable](../essentially-undecidable-theory.md). Then one can effectively find from that uniform index of $U$ a uniform index of a consistent recursively enumerable first-order theory $V$ in a finite signature such that:

1. $V$ is [essentially hereditarily undecidable](definitions-and-basic-properties/essentially-hereditarily-undecidable-theory.md);
2. $V$ is [effectively inseparable](boolean-isomorphism-and-inseparability/effectively-inseparable-theory.md);
3. $V$ does not [interpret](definitions-and-basic-properties/interpretability-of-first-order-theories.md) $U$ ($V \not\rhd U$).

Both $U$ and $V$ are required to be consistent, matching the setting of Sections 2.4 and 7 of the source.

## Remarks

The source's claims beyond the statement above. Visser states that the proof combines the construction idea of Hanf (1965), Theorem 3.2 (not read; unverified), with the plan of Murwanashyaka, Pakhomov and Visser (2024), Section 4.2 (not read; unverified) (Section 7, p. 556), gives the proof for parameter-free translations while noting in footnote 16 (p. 557) that a minor adaptation adds parameters, and observes on p. 558 that combining Theorem 44 with closure under interpretability infima (Theorem 15(b)) gives a second proof of [non-minimality](no-minimal-essentially-hereditarily-undecidable-theory.md).

## Depends on

- [Essentially undecidable theory](../essentially-undecidable-theory.md)
- [Essentially hereditarily undecidable theory](definitions-and-basic-properties/essentially-hereditarily-undecidable-theory.md)
- [Interpretability of first-order theories](definitions-and-basic-properties/interpretability-of-first-order-theories.md)
- [Effectively inseparable theory](boolean-isomorphism-and-inseparability/effectively-inseparable-theory.md)
- [Consistent set of formulas](../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Standard enumeration of the recursively enumerable sets](../../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)

## Proof depends on

- [Hanf's inseparability criterion for essential hereditary undecidability](definitions-and-basic-properties/hanf-inseparability-criterion.md)
- [Recursive Boolean isomorphism of first-order theories](boolean-isomorphism-and-inseparability/recursive-boolean-isomorphism-of-theories.md)
- [Peretyat'kin's finitely axiomatized recursively Boolean isomorphic theory](boolean-isomorphism-and-inseparability/peretyat-kin-finitely-axiomatized-boolean-isomorphic-theory.md)
- [Janiczak's theory of an equivalence relation](boolean-isomorphism-and-inseparability/janiczak-s-theory-of-an-equivalence-relation.md)
- [Mutual independence of the cardinality sentences over Janiczak's theory](boolean-isomorphism-and-inseparability/sentences-an-are-mutually-independent-over-jan.md)
- [Every sentence over Janiczak's theory is equivalent to a Boolean combination of cardinality sentences](boolean-isomorphism-and-inseparability/janiczak-boolean-combinations-over-jan.md)
- [Modified Kleene inseparable sets](boolean-isomorphism-and-inseparability/kleene-modified-inseparable-sets.md)
- [Modified Kleene sets restricted to a column-hitting RE set are effectively inseparable](boolean-isomorphism-and-inseparability/kleene-modified-sets-restricted-to-re-set-are-effectively-inseparable.md)
- [Theories interpreting an essentially undecidable theory are undecidable](../theories-interpreting-an-essentially.md)
- [Decidable Consequences of re](../../decidable-consequences-of-re.md)
- [Soundness and completeness of first-order natural deduction](../../../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md)
- [The inverse of a computable bijection is computable](../../../../../TheoryOfComputation/degrees-and-hierarchies/recursive-isomorphism-and-1-equivalence/computable-inv-fun-of-bijective.md)

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 7, Theorem 44, its proof, and footnote 16, pp. 556–558.
- W. Hanf, "Model-theoretic methods in the study of elementary logic", in *The Theory of Models*, North-Holland, 1965, pp. 132–145, Theorem 3.2 (not read; unverified); cited through Visser (2024), Section 7, p. 556.
- J. Murwanashyaka, F. Pakhomov and A. Visser, "There are no minimal essentially undecidable theories", *Journal of Logic and Computation* 34(6):1159–1171, 2024, <https://doi.org/10.1093/logcom/exad005>, Theorem 1.1 and Section 4.2 (not read; unverified); cited through Visser (2024), Section 7, p. 556.
