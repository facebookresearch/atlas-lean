# Absolute integral closedness of a normal domain and its fraction field

Let $A$ be a normal integral domain, meaning a commutative integral domain integrally closed in its field of fractions $K$. Then $A$ is absolutely integrally closed if and only if $K$ is an algebraically closed field. No Noetherian hypothesis is imposed.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md)
- [The elements integral over a commutative ring form a subalgebra](../../algebraic-integers-ring.md)
- [Absolutely integrally closed ring](definition.md)

## Proof depends on

- [Localizations of absolutely integrally closed rings](localizations.md)
- [Recovering absolute integral closedness from a localization](descent.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md)

## Expansion

The missing local inputs are the construction of the field of fractions as a localization, the normal-domain definition, and the equivalence of algebraic closedness and monic splitting for a field.

## Related results

- [Normal domain](https://github.com/facebookresearch/atlas-lean/blob/a128260e9f1199514a1ca5128e81b18d946569ab/graph/roadmap/RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md)
- [Fraction classes of an integral domain form a field](https://github.com/facebookresearch/atlas-lean/blob/b415e207de8646d11c350e4037de67ec95d97624/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Four criteria for an algebraically closed field](https://github.com/facebookresearch/atlas-lean/blob/7ca7992c35a8ccfca76315852bcb815cb1e67865/graph/roadmap/FieldTheory/extensions-and-closure/algebraic-closure-and-polynomial-roots/criteria-for-an-algebraically-closed-field.md)

## Sources

- The Stacks Project, *More on Algebra*, section “Absolute integral closure,” [Tag 0DCQ](https://stacks.math.columbia.edu/tag/0DCQ), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex), normal-domain criterion and proof.
- Rankeya Datta, [*Polygons in Quadratically Closed Rings and Properties of n-adically Closed Rings*](https://arxiv.org/pdf/1209.2220v1), arXiv:1209.2220v1 (2012), §3, Definition 3.1 and Lemma 3.3, pp. 2–3, for the fraction-field and monic-splitting characterizations for domains.
