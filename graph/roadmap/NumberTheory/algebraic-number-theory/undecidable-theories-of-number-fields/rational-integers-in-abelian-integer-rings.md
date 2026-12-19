# Defining the rational integers among the algebraic integers in abelian fields with finite ramification

Let $A/\mathbb Q$ be algebraic and Galois with abelian Galois group, possibly of infinite degree. Assume only finitely many rational primes ramify in $A$: there is a single finite set containing the ramified primes of every number field contained in $A$.

Let $\mathcal O_A$ be the integral closure of $\mathbb Z$ in $A$. There exists a first-order formula $\eta(x)$ in $\{+,\cdot,0,1\}$ with equality, possibly with finitely many parameters from $\mathcal O_A$, such that

$$
\{a\in\mathcal O_A:\mathcal O_A\models\eta(a)\}=\mathbb Z\cdot 1_{\mathcal O_A}.
$$

The formula may depend on $A$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Number fields and the integral closure of $\mathbb Z$](../number-fields-embeddings/ring-of-integers.md)
- [Galois groups and the finite Galois criterion](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)
- [Normal field extension](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/normal-field-extension.md)
- [Boundedness of primes by the $q$-part of local degrees](local-degree-boundedness.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on

- [Defining the rational integers in abelian fields with finite ramification](rational-integers-in-abelian-fields.md)
- The fraction field of the ring of integers of a number field is that field (`IsFractionRing` instance in Mathlib, `Mathlib/NumberTheory/NumberField/Basic.lean`).

## Sources

- A. Shlapentokh, [*First-order decidability and definability of integers in infinite algebraic extensions of the rational numbers*](https://doi.org/10.1007/s11856-018-1708-y), *Israel Journal of Mathematics* **226** (2018), 579–633. Locations in [arXiv:1307.0743v3](https://arxiv.org/pdf/1307.0743v3): Corollary 7.7 and the fraction-field argument immediately before it, p. 32.
