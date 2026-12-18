# Linear transvections

Let $V$ be a left module over a ring $R$, with $f:V\to R$ a linear functional and $v\in V$ such that $f(v)=0$. The associated transvection is the linear automorphism $x\mapsto x+f(x)v$ of $V$. Its inverse sends $x$ to $x-f(x)v$. Neither $f$ nor $v$ need be nonzero.

## Idea

The functional measures how far to shift in the direction of $v$. It vanishes on that direction.

## Statements

- [The shear defined by a functional and a vector in its kernel](invertible-shear.md) — `LinearEquiv.transvection`.
- [A linear map obtained by a functional and a vector](functional-update.md) — the underlying map without the kernel assumption.
- [An elementary transvection has determinant one](off-diagonal-determinant.md) — the elementary matrix case.
