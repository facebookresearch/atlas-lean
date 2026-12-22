# Linear transvections

Let $V$ be a left module over a ring $R$, with $f:V\to R$ a linear functional and $v\in V$ such that $f(v)=0$. The associated transvection is the linear automorphism $x\mapsto x+f(x)v$ of $V$. Its inverse sends $x$ to $x-f(x)v$. Neither $f$ nor $v$ need be nonzero.

## Idea

The displacement is along $v$, and shifting along $v$ does not alter the value of $f$ because $f(v)=0$. To undo the shift, use the same value of $f$ and shift in the opposite direction.

Source: Mathlib, [the forward and inverse shears](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Transvection/Basic.lean#L137 "LinearEquiv.transvection").

## Statements

- [The shear defined by a functional and a vector in its kernel](invertible-shear.md) — `LinearEquiv.transvection`.
- [A linear map obtained by a functional and a vector](functional-update.md) — the underlying map without the kernel assumption.
- [A transvection matrix with distinct indices has determinant one](off-diagonal-determinant.md) — computes the determinant for an off-diagonal coordinate shear, including the identity shear.
