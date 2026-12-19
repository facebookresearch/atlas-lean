# Interpretability between recursively enumerable theories is a Σ⁰₃ predicate

Fix a computable uniform coding of finite first-order signatures, their sentences, and their translations, and represent each recursively enumerable theory $T_k$ by an index $k \in \mathbb{N}$ of its finite signature together with an index of its recursively enumerable axiom set in the [standard enumeration of the recursively enumerable sets](../../../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md). Let $U^\star$ be any fixed recursively enumerable first-order theory in a finite signature. Then the set of indices of theories that [interpret](../definitions-and-basic-properties/interpretability-of-first-order-theories.md) $U^\star$,

$$\{ k \in \mathbb{N} \mid T_k \rhd U^\star \},$$

belongs to the [arithmetical class $\Sigma_3$](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) (that is, $\Sigma^0_3$), for the notion of interpretation fixed in Section 2.1 of the source.

For malformed indices $k$ (codes not naming a valid finite signature and RE axiom set), the predicate is taken to be false.

## Depends on

- [Interpretability of first-order theories](../definitions-and-basic-properties/interpretability-of-first-order-theories.md)
- [Standard enumeration of the recursively enumerable sets](../../../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)
- [The arithmetical class $\Sigma_n$](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 7, proof of Theorem 41, p. 556.
