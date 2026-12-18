# Counting invertible matrices by determinant

Let $R$ be a commutative ring and $I$ a nonempty finite index set with decidable equality. Write $\mathrm{GL}_I(R)$ for the group of invertible $I$-by-$I$ matrices, $\mathrm{SL}_I(R)$ for those of determinant one and $R^\times$ for the units. With $N(X)$ denoting the number of elements of a finite set $X$ and zero for an infinite set,

$$
N(\mathrm{SL}_I(R))\,N(R^\times)=N(\mathrm{GL}_I(R)).
$$

## Idea

Group the matrices by determinant. The fibre over $1$ is the special linear group, and every other fibre is one of its cosets. Every unit occurs: put it in one diagonal entry of the identity matrix. This is where the assumption that the index set is nonempty enters.

Sources:

- Mathlib, [surjectivity of the determinant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean#L111 "Matrix.GeneralLinearGroup.det_surjective").
- Mathlib, [the kernel and coset count](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Card.lean#L73 "Matrix.card_SL_mul_card_units").

## Statements

- [Counting determinant-one matrices and units](determinant-one-count.md) — `Matrix.card_SL_mul_card_units`.
