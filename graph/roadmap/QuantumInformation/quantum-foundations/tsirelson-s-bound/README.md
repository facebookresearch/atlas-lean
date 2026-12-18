# Tsirelson's bound

Mathlib's theorem `tsirelson_inequality`: let $A_0, A_1, B_0, B_1$ be a CHSH tuple in an ordered $\ast$-algebra over $\mathbb R$ whose nonnegative elements are the finite sums of elements $s^\*s$, with the compatibility conditions of the main statement below. That is, each of the four elements is self-adjoint and squares to $1$, and each $A_i$ commutes with each $B_j$. Then the CHSH combination $A_0B_0 + A_0B_1 + A_1B_0 - A_1B_1$ is at most $2\sqrt 2\cdot 1$. The algebra need not be commutative.

## Idea

The four elements model two pairs of $\pm1$-valued observables held by two separated parties. When everything commutes, as for classical random variables, the CHSH combination is at most $2$; this is the CHSH form of Bell's inequality. Without commutation the bound becomes $2\sqrt 2$. The proof writes $2\sqrt 2 - (A_0B_0 + A_0B_1 + A_1B_0 - A_1B_1)$ as a positive multiple of $P^2+Q^2$ for two self-adjoint elements $P, Q$, so the difference is nonnegative. The value $2\sqrt 2$ is reached by $4\times 4$ matrices.

## Statements

- [Tsirelson's inequality for CHSH tuples](tsirelson-inequality.md): the main statement, `tsirelson_inequality`.
- [CHSH inequality in a commutative algebra](chsh-inequality-commutative.md): the classical bound $2$, `CHSH_inequality_of_comm`.

## In Mathlib

- [CHSH tuples](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/CHSH.lean#L88 "IsCHSHTuple")
- [The identity behind the commutative bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/CHSH.lean#L104 "CHSH_id")
