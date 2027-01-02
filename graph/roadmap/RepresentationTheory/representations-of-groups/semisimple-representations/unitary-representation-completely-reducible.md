# Finite-dimensional unitary representations are completely reducible

Let $G$ be any group and let $V$ be a finite-dimensional unitary representation of $G$: a
representation $\rho \colon G \to GL(V)$ on a finite-dimensional complex vector space $V$ with a
positive definite Hermitian form $(\cdot, \cdot)$ such that
$(\rho(g) v, \rho(g) w) = (v, w)$ for all $g \in G$ and $v, w \in V$. Then $V$ is completely
reducible: it is isomorphic to a direct sum of irreducible representations of $G$.

## Depends on

- [Unitary finite-dimensional representation](unitary-finite-dimensional-representation.md), for unitary representations
- [Equivalence with modules over the group algebra](../representations-as-modules-over-monoid-algebras/equivalence-with-the-module-category.md), to view the representation as a module
- [Decomposition into simple modules](../../../Algebra/modules/simple-and-semisimple-modules/decomposition.md), for complete reducibility

## Remarks

Kowalski proves this by taking orthogonal complements of subrepresentations, and notes that this
theorem together with
[Complex representations of a finite group admit a unitary structure](finite-group-unitary-structure.md)
gives a second proof of Maschke's theorem over $\mathbb{C}$; see
[Maschke's theorem](../../finite-group-representations/maschke-s-theorem/maschke-decomposition.md).

## Sources

- E. Kowalski, [*Representation theory*](https://people.math.ethz.ch/~kowalski/representation-theory.pdf), version of 17 February 2017, Definition 3.4.1 and Remark 3.4.2(1), p. 112; Proposition 3.4.14 and its proof, p. 118; Remark 4.1.3 and Proposition 4.1.4, p. 125.
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, Definition 2.1, p. 23; Theorem 3.12, p. 39. (not read; unverified)
