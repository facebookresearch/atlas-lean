# Coset decomposition of an induced module

Let $k$ be a field, $H$ a subgroup of a group $G$, and $S$ a left $k[H]$-module. For $g \in G$ put $g \otimes S = \{g \otimes s : s \in S\} \subseteq k[G] \otimes_{k[H]} S$. Then:

1. $g \otimes S$ depends only on the left coset $gH$, and $s \mapsto g \otimes s$ is an isomorphism of $k$-vector spaces $S \to g \otimes S$;
2. $k[G] \otimes_{k[H]} S$ is the internal direct sum of the subspaces $g \otimes S$, one for each left coset $gH$;
3. $x(g \otimes S) = xg \otimes S$ for all $x, g \in G$.

Neither $G$ nor the index of $H$ is assumed finite.

## Depends on

- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Induce Scalars](../../../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md)
- [Balanced](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/balanced.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Proof depends on

None.

## Expansion

A good expansion first compares the statement with Proposition 4.3.1 of the book of Webb cited below, which is for finite groups. It then states separately that $k[G]$ is a free right $k[H]$-module with a basis of coset representatives, and that the tensor product with $S$ commutes with direct sums.

## Sources

- The main result is derived here.
- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §4.3, Proposition 4.3.1 and proof, pp. 54–55, for finite $G$ over a commutative ring.
