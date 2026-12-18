# Defining the integers using one completely bounded prime and an elliptic curve

Let $q$ be a rational prime and $L/\mathbb Q$ an infinite algebraic extension. Assume some rational prime $p$, possibly $q$ itself, is completely $q$-bounded in $L$. This means that there is a number field $M\subset L$ such that for every number field $M\subseteq F\subset L$, every place $v$ of $M$ over $p$ and every place $w$ of $F$ over $v$,

$$
q\nmid [F_w:M_v].
$$

Here $F_w$ and $M_v$ are the completions at the indicated places. Assume also that an elliptic curve $E$ over $L$ has finitely generated group $E(L)$ of positive rank, meaning $\dim_{\mathbb Q}(E(L)\otimes_{\mathbb Z}\mathbb Q)>0$.

Then the rational integers $\mathbb Z$ inside $L$ are first-order definable in $L$, and the first-order theory of $L$ in the language of rings is undecidable.

## Depends on

- [Algebraic extension of fields](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-extension.md)
- [Prime number](../../primes-primality/prime-number.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Places of a number field](../../algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/place.md)
- [The local degree is the product of ramification index and inertia degree](../../algebraic-number-theory/discriminants-ramification/completions-of-number-fields-at-finite-places/finrank-adic-completion-eq-ramification.md)
- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finitely many algebraic elements generate a finite extension](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/finitely-generated-algebraic-extension-is-finite.md)
- [Simultaneous approximation above one prime detects field membership](simultaneous-prime-approximation-and-field-membership.md)
- [Defining a number field by elliptic curve points](defining-a-number-field-by-elliptic-curve-points.md)
- [Definability of the ring of integers of a number field and of the rational integers in that ring, clause 1](../../algebraic-number-theory/undecidable-theories-of-number-fields/theories-of-number-fields-are-undecidable.md)
- [The first-order theory of the ring of integers is undecidable](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/the-ring-of-integers-has-undecidable-theory.md)

## Expansion

Descend the coefficients of a Weierstrass equation and the coordinates of a finite generating set together with a completely bounding field to a single number field $G$. Verify $E(G)=E(L)$ and complete boundedness above the chosen prime. In the definition of $G$, require simultaneous approximation by the same element at all places over one prime of $G$. Relativize the number-field definitions of $\mathcal O_G$ and $\mathbb Z$ to this subfield. Remove any algebraic parameters before reducing the theory of $\mathbb Z$ to that of $L$.

## Sources

- A. Shlapentokh, [*First-order decidability and definability of integers in infinite algebraic extensions of the rational numbers*](https://doi.org/10.1007/s11856-018-1708-y), Israel J. Math. 226 (2018), 579–633, [arXiv:1307.0743v3](https://arxiv.org/pdf/1307.0743v3#page=35), §8, Proposition 8.3 and Theorems 8.4–8.5, pp. 33–35; §2.4, p. 7, on allowing $p=q$; §4, Notation 4.1 and Definition 4.2, pp. 16–17, for local degrees and complete boundedness.
