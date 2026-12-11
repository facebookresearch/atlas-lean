# Linear code equivalence in ZPP with an MKTP oracle

Let two rank-$d$ generator matrices of size $d\times n$ over the finite field $\mathbb F_q$ specify codes by their row spaces. Deciding whether some permutation of the $n$ coordinates carries the first row space onto the second belongs to $\mathrm{ZPP}^{\mathrm{MKTP}}$: an MKTP oracle gives a zero-error randomized decision algorithm of expected polynomial running time. Equivalence here permits coordinate permutations, not arbitrary coordinate scalings.

## Proof idea

The symmetric group acts by permuting columns. Reduced row echelon form is computable in polynomial time and identifies equal row spaces, regardless of the generating basis. It supplies the object invariant in the group criterion.

## Depends on

- [Linear code](../../../../InformationTheory/error-correcting-codes/linear-codes/linear-code.md)
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)

## Proof depends on

- [Group criteria for zero-error isomorphism with an MKTP oracle](group-criteria-for-zpp-with-mktp.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)
- [Uniqueness of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/is-reduced-row-echelon-unique-of-row-equ.md)

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, §6, Corollary 6.1 (Corollary 2 in [arXiv v1](https://arxiv.org/abs/1710.09806v1)).
