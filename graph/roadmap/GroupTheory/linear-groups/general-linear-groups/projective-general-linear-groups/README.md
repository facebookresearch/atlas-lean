# Projective general linear groups

For a commutative ring $R$ and a finite index set $I$ with decidable equality, let $G$ be the group of invertible $I$-by-$I$ matrices over $R$. The projective general linear group $\mathrm{PGL}_I(R)$ is $G/Z(G)$, where $Z(G)$ consists of the elements commuting with every element of $G$. The index set may be empty. Its elements are cosets: the product of the classes of $A$ and $B$ is the class of $AB$, the identity is the class of the identity matrix, and inversion takes the class of $A$ to that of $A^{-1}$.

## Idea

Multiplying an invertible matrix by a unit scalar changes the representative, but not its projective class. This is the only ambiguity: two representatives of one class differ by such a scalar. Over a field, this rescaling leaves the image of each line unchanged.

Source: Mathlib, [equality of projective classes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Projective.lean#L63 "Matrix.ProjGenLinGroup.mk_eq_mk_iff").

## Statements

- [The general linear group modulo its centre](projective-general-linear-group.md) — `Matrix.ProjGenLinGroup`.
- [The projective special linear group embeds in the projective general linear group](projective-inclusion.md) — identifies the subgroup of projective classes represented by determinant-one matrices.

## In Mathlib

- [The projective quotient of the determinant-one group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean#L36 "Matrix.ProjectiveSpecialLinearGroup")
