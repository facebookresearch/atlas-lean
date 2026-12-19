# Undecidability for rings of integers of abelian fields with finitely many ramified primes

Let $A/\mathbb Q$ be algebraic and Galois with abelian Galois group, possibly of infinite degree. Assume only finitely many rational primes ramify in $A$: there is a single finite set containing the ramified primes of every number field contained in $A$.

Let $\mathcal O_A$ be the integral closure of $\mathbb Z$ in $A$. The complete first-order theory of $\mathcal O_A$ in the ring language $\{+,\cdot,0,1\}$ with equality and no parameters is undecidable. For any fixed effective coding of sentences, there is no algorithm deciding whether a given sentence holds in $\mathcal O_A$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Number fields and the integral closure of $\mathbb Z$](../number-fields-embeddings/ring-of-integers.md)
- [Galois groups and the finite Galois criterion](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)
- [Normal field extension](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/normal-field-extension.md)
- [Boundedness of primes by the $q$-part of local degrees](local-degree-boundedness.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Defining the rational integers among the algebraic integers in abelian fields with finite ramification](rational-integers-in-abelian-integer-rings.md)
- [Defining the rational integers in the field](rational-integers-in-abelian-fields.md), with parameters removed by the [primitive element theorem](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/primitive-element-theorem.md), [transitivity on conjugate roots](../../../FieldTheory/galois-theory/finite-galois-extensions/solvability-by-radicals/cubic-and-quartic-galois-groups/transitivity-on-roots.md) and [surjectivity of restriction to the splitting field](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixing-subgroup-restrict-surjective.md).
- [Fraction classes and their operations](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md) and the [canonical embedding](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md) for the transfer to $\mathcal O_A$ without naming any parameters.
- The integral closure of $\mathbb Z$ in $A$ has fraction field $A$ (Mathlib, `integralClosure.isFractionRing_of_algebraic`).
- [Undecidability of the first-order theory of the ring of integers](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/the-ring-of-integers-has-undecidable-theory.md)

## Expansion

Separate the parameter-free interpretation of $A=\operatorname{Frac}(\mathcal O_A)$ by pairs from the effective relativization of integer sentences. The interpretation must carry the parameter-free field definition of $\mathbb Z$ to a parameter-free definition on inputs $(x,1)$, not just give a definition with ring parameters.

## Sources

- Mathlib, [`integralClosure.isFractionRing_of_algebraic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L431-L433), for the fraction field of the integral closure.

- A. Shlapentokh, [*First-order decidability and definability of integers in infinite algebraic extensions of the rational numbers*](https://doi.org/10.1007/s11856-018-1708-y), *Israel Journal of Mathematics* **226** (2018), 579–633. Locations in [arXiv:1307.0743v3](https://arxiv.org/pdf/1307.0743v3): Corollary 7.7, p. 32.
