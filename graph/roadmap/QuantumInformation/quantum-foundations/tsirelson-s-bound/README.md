# Tsirelson's bound

Mathlib's theorem `tsirelson_inequality`: let $R$ be a ring with a partial order and an involution $x\mapsto x^{\ast}$ that preserves addition and reverses products, in which $x\le y$ holds exactly when $y-x$ is a finite sum of elements $s^{\ast}s$. Suppose $R$ is an algebra over $\mathbb R$ in which multiplying by a nonnegative real number preserves the order, multiplying a nonnegative element by real numbers is monotone in the scalar, and $(r\,x)^{\ast}=r\,x^{\ast}$ for every real $r$. Let $A_0, A_1, B_0, B_1$ be a CHSH tuple: each of the four elements is self-adjoint and squares to $1$, and each $A_i$ commutes with each $B_j$. Then the CHSH combination $A_0B_0 + A_0B_1 + A_1B_0 - A_1B_1$ is at most $2\sqrt 2\cdot 1$. The algebra need not be commutative: $A_0$ need not commute with $A_1$, nor $B_0$ with $B_1$.

## Idea

The four elements model two pairs of $\pm1$-valued observables held by two separated parties. When everything commutes, as for classical random variables, the CHSH combination is at most $2$; this is the CHSH form of Bell's inequality. If only the commutation within each party is dropped, so that each $A_i$ still commutes with each $B_j$ but $A_0$ need not commute with $A_1$ nor $B_0$ with $B_1$, the bound becomes $2\sqrt 2$. The proof writes $2\sqrt 2 - (A_0B_0 + A_0B_1 + A_1B_0 - A_1B_1)$ as a positive multiple of $P^2+Q^2$ for two self-adjoint elements $P, Q$, so the difference is nonnegative. The bound is sharp: for suitable $4\times 4$ matrices, $2\sqrt 2$ is an eigenvalue of the CHSH operator.

## Statements

- [Tsirelson's inequality for CHSH tuples](tsirelson-inequality.md): the main statement, `tsirelson_inequality`.
- [CHSH inequality in a commutative algebra](chsh-inequality-commutative.md): the classical bound $2$, `CHSH_inequality_of_comm`.

## In Mathlib

- [CHSH tuples](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/CHSH.lean#L88 "IsCHSHTuple")
- [The identity behind the commutative bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/CHSH.lean#L104 "CHSH_id")
