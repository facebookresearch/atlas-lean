# Uniqueness of the unitary structure on an irreducible representation

Let $G$ be a finite group and $\rho \colon G \to GL(V)$ an irreducible representation of $G$ on a
finite-dimensional complex vector space $V$: $V \neq 0$ and the only subspaces of $V$ invariant
under every $\rho(g)$ are $0$ and $V$. If $B_1$ and $B_2$ are positive definite Hermitian forms on
$V$, both invariant under $G$ ($B_j(\rho(g) v, \rho(g) w) = B_j(v, w)$ for all $g \in G$,
$v, w \in V$ and $j = 1, 2$), then $B_2 = \lambda B_1$ for some real number $\lambda > 0$.

## Depends on

- [Unitary finite-dimensional representation](unitary-finite-dimensional-representation.md), for unitary structures
- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for irreducible representations, which are the simple $\mathbb{C}[G]$-modules

## Proof depends on

- [Schur's lemma over an algebraically closed field](../../finite-group-representations/schur-s-lemma-and-multiplicities/schur-lemma-algebraically-closed.md), for the operator $A$ with $B_1(v, w) = B_2(A v, w)$

## Remarks

Existence is [Complex representations of a finite group admit a unitary structure](finite-group-unitary-structure.md).

## Sources

- E. Kowalski, [*Representation theory*](https://people.math.ethz.ch/~kowalski/representation-theory.pdf), version of 17 February 2017, Definition 2.2.5(1), p. 21 (irreducibility); proof of Proposition 3.4.17, p. 121 (the positive scalar operator $\Phi^*\Phi$); Exercise 3.4.20, p. 121 (poses the invariant-inner-product formulation); Proposition 6.2.1 and its proof, pp. 252–253 (uniqueness for irreducibles, including finite groups).
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, §3.6, Theorem 3.11, second sentence and proof, p. 39. (not read; unverified)
