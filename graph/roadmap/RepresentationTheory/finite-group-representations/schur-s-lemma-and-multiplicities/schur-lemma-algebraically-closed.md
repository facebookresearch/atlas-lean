# Schur's lemma over an algebraically closed field

Let $k$ be an algebraically closed field and $A$ a nonzero associative algebra over $k$ with a
unit. Let $V$ be a finite-dimensional irreducible representation of $A$: a $k$-vector space
$V \neq 0$ of finite dimension with an algebra homomorphism $A \to \operatorname{End} V$, whose only
subspaces invariant under every $a \in A$ are $0$ and $V$. If $\varphi \colon V \to V$ is an
intertwining operator, that is, a $k$-linear map with $\varphi(a v) = a \varphi(v)$ for all
$a \in A$ and $v \in V$, then $\varphi = \lambda \cdot \mathrm{Id}_V$ for some $\lambda \in k$.

## Depends on

- [Module over a semiring](../../../Algebra/modules/module.md), for representations of $A$ as left $A$-modules
- [Linear map](../../../Algebra/modules/linear-map.md), for intertwining operators, which are the $A$-linear maps
- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for irreducible representations, which are the simple $A$-modules

## Proof depends on

- [Schur's lemma](schur-lemma.md), applied to $\varphi - \lambda \cdot \mathrm{Id}_V$ for an eigenvalue $\lambda$ of $\varphi$

## Remarks

Mathlib proves that the map $\lambda \mapsto \lambda \cdot \mathrm{Id}_V$ from $k$ to the
intertwining operators of such a $V$ is bijective, for modules over a $k$-algebra
([bijectivity for algebras](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/AlgebraRepresentation/Basic.lean#L27 "IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed"))
and for representations of a monoid
([bijectivity for monoids](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Irreducible.lean#L75 "Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed")).

For representations of finite groups, see also
[Schur's lemma for an operator commuting with an irreducible representation](../fourier-transform-on-finite-groups/exists-eq-smul-one-of-commute.md),
[Schur's lemma for central elements of the group algebra](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/exists-scalar-of-central.md)
and [Schur's lemma, dimension form](finrank-intertwining-map-eq-one-or-zero.md).

## Sources

- A. Savage, [*(Topics in) Algebra I*](https://alistairsavage.ca/mat5141/notes/MAT5141-Algebra_I.pdf), Fall 2018, Definition 4.1.1, p. 69; Lemma 4.2.1(c) and its proof, p. 74.
- E. Kowalski, [*Representation theory*](https://people.math.ethz.ch/~kowalski/representation-theory.pdf), version of 17 February 2017, §3.1, p. 98 (the algebra action on a vector space).
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, Definitions 1.9, 1.12 and 1.13, pp. 7–8; Corollary 1.17, p. 9. (not read; unverified)
