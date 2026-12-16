# Brauer’s count of simple modules in characteristic p

Let $G$ be a finite group and let $k$ be a splitting field for $G$ of characteristic $p>0$. The number of isomorphism classes of simple $k[G]$-modules equals the number of conjugacy classes in $G$ consisting of elements whose order is prime to $p$.

## Depends on

- [Group algebra of a finite group](group-algebra-of-a-finite-group.md)
- [Splitting field for representations of a finite group](splitting-field-of-a-finite-group.md)
- [Simple module over a ring](../../../Algebra/modules/simple-module.md)
- [Conjugacy class](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md)
- [P Regular Class Count](../../../GroupTheory/characters-of-finite-groups/brauer-character-class-bound/p-regular-class-count.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Conjugacy-class coefficient sums detect the commutator subspace](commutator-subspace-of-a-group-algebra.md)
- [Elements with a p-power in the commutator span form a subspace containing it](p-power-subspace-of-the-commutator-span.md)
- [The commutator subspace of a matrix algebra is the trace-zero matrices](commutator-subspace-of-a-matrix-algebra.md)
- [The number of simple modules equals the codimension of the p-power commutator subspace](number-of-simple-modules-equals-codimension-of-t.md)
- [Group elements factor uniquely as commuting p-regular and p-singular parts](commuting-p-regular-p-singular-factorization.md)

## Expansion

- Define $S$, for a finite-dimensional algebra $A$ over a field, as the linear span of all commutators $ab - ba$ with $a, b \in A$ (Webb, 2016, §9.3, p. 145).

- Define $T$, for such an algebra $A$ over a field of characteristic $p$, as the set of $r \in A$ with $r^{p^n} \in S$ for some integer $n > 0$ (Webb, 2016, §9.3, p. 145).

- Prove that for $G$ finite and $k$ a field of characteristic $p$, the images in $k[G]/T$ of representatives of the $p$-regular conjugacy classes of $G$ form a basis of $k[G]/T$, with $S$ and $T$ as in the Define steps (Webb, 2016, proof of Theorem 9.3.6, p. 147).

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §9.3, definition of $p$-regular elements, p. 146, and Theorem 9.3.6 and proof, p. 147.
