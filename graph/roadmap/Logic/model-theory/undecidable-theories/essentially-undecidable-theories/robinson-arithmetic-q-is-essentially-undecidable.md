# Robinson arithmetic Q is essentially undecidable

Robinson's finitely axiomatized arithmetic Q is essentially undecidable: every consistent extension of Q in its language is undecidable. Moreover Q is minimal with this property for its standard axiomatization.

**Theorem (Tarski, Mostowski and Robinson).** A first-order theory $U$ is *essentially undecidable* if every consistent extension of $U$ in the same language is undecidable. [Robinson's arithmetic Q](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md), axiomatized by its seven standard axioms, is essentially undecidable. Moreover, every theory axiomatized by a proper subset of these seven axioms has a decidable consistent extension.

In particular Q itself, and every consistent theory in the language of arithmetic that contains Q, such as Peano arithmetic, is undecidable.

## Depends on

- [Language of arithmetic](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Robinson's arithmetic Q](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md)
- [Peano arithmetic](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md)
- [Essentially undecidable theory](essentially-undecidable-theory.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Consistent set of formulas](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Proof depends on

- [Robinson's theory R](robinson-s-theory-r/robinson-s-theory-r.md)
- [Robinson's theory R is essentially undecidable](robinson-s-theory-r/robinson-s-theory-r-is-essentially-undecidable.md)
- [Soundness and completeness of first-order natural deduction](../../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md)
- [The natural numbers are a model of Q](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/nat-models-q.md)
- [The natural numbers are a model of Peano arithmetic](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/nat-models-pa.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Cooper's theorem](../../../../TheoryOfComputation/decision-procedures/presburger-arithmetic-and-real-addition/cooper-s-theorem.md)
- [Quantifier elimination yields quantifier-free formulas over the reals](../../quantifier-elimination-for-real-closed-fields/is-qf-qe.md)
- [Quantifier elimination preserves truth over the reals](../../quantifier-elimination-for-real-closed-fields/holds-qe.md)

## Expansion

**Essential undecidability.** Prove that Q extends R: check that Q proves every instance of the five schemes of R, with $x \le y$ abbreviating $\exists z\,(z+x=y)$ rather than naming a primitive relation. Use the same effective coding of terms and formulas for both theories, with a computable map from numbers to codes of [numerals](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md).

The alternative proof by the [diagonal lemma](../../../proof-theory/arithmetization-of-syntax-and-the-diagonal-lemma.md) needs representability of every total recursive function in Q and strong representation in Q of the set of Gödel numbers of the theorems of a hypothetical consistent decidable extension. Distinguish this from [representability in R](robinson-s-theory-r/recursive-functions-are-represented-in-r.md).

**Minimality.** For each omitted axiom, exhibit a model of the other six and prove that its complete theory is a decidable consistent extension (Chapter 2, Theorem 11 of the original). Separate the seven cases by the decision procedure to be supplied:

- [Q1](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/q-axiom-one.md) and [Q2](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/q-axiom-two.md): evaluation in finite models.
- [Q3](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/q-axiom-three.md), [Q4](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/q-axiom-four.md), [Q5](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/q-axiom-five.md) and [Q6](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/q-axiom-six.md): reductions to Presburger arithmetic.
- [Q7](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/q-axiom-seven.md): reduction to the ordered real field.

For each reduction, verify that the translation preserves truth and that both translation and quantifier elimination are computable.

## Sources

- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, Studies in Logic and the Foundations of Mathematics, North-Holland, 1953 (original source, cited beside the copy read): Chapter 2.
- J. Murwanashyaka, F. Pakhomov and A. Visser, "There are no minimal essentially undecidable theories", *Journal of Logic and Computation* 34(6):1159–1171, 2024, doi:10.1093/logcom/exad005; read as arXiv:2207.08174v2, <https://arxiv.org/abs/2207.08174v2>: Section 1 (minimality of Q, citing Chapter 2, Theorem 11 of the book) and Section 2 (Q and R as essentially undecidable theories).
