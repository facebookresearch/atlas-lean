# Composition and inversion of dual-number permutations in three tables

Let $k$ be a finite field and $D=k[T]/(T^2)$, with $\alpha$ the class of $T$. For a permutation $G$ of $k$, a function $U:k\to k^\times$ and a function $V:k\to k$, put

$$
A(G,U,V)(a+b\alpha)=G(a)+(bU(a)+V(a))\alpha\qquad(a,b\in k).
$$

These triples parametrize the polynomial permutations of $D$ with coefficients in $D$ bijectively. In these coordinates composition, with the second map applied first, is

$$
(G_1,U_1,V_1)(G_2,U_2,V_2)=
\bigl(G_1\circ G_2,(U_1\circ G_2)U_2,(U_1\circ G_2)V_2+V_1\circ G_2\bigr).
$$

The identity is $(\mathrm{id},1,0)$ and the inverse of $(G,U,V)$ is

$$
\left(G^{-1},\frac{1}{U\circ G^{-1}},-\frac{V\circ G^{-1}}{U\circ G^{-1}}\right).
$$

All arithmetic on functions is pointwise. The translation table $V$ is allowed because the coefficients may have a nonzero $\alpha$ component.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Quotient ring of a commutative ring by an ideal](../../ideals-and-ideal-operations/quotient-ring.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Three independent tables for polynomial maps on dual numbers](../polynomial-maps-on-dual-numbers/independent-value-tables.md)

## Proof depends on

- [Evaluation in the two coordinates of a dual number](../polynomial-maps-on-dual-numbers/evaluation-in-two-coordinates.md)
- [The derivative test for a permutation of the dual numbers](../polynomial-maps-on-dual-numbers/permutation-test.md)

## Expansion

Check the source for the order of composition. Recover the translation and multiplier from the values at $a$ and $a+\alpha$ before using polynomial representatives.

## Sources

- Amr Ali Al-Maktry, *On the group of unit-valued polynomial functions*, Applicable Algebra in Engineering, Communication and Computing 34 (2023), 521–537, DOI 10.1007/s00200-021-00510-x. The three-table calculation is in the contributing change.
