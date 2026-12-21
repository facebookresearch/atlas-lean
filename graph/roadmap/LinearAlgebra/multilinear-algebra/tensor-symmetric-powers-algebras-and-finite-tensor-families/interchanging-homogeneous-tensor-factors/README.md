# Interchanging homogeneous tensor factors

Let $R$ be a commutative ring and $I$ a commutative semiring of degrees with decidable equality. Equip the integer units $\{1,-1\}$, written additively for their group operation, with an $I$-module structure (`Module I (Additive ℤˣ)`). In multiplicative notation the action of $k\in I$ on $-1$ is the sign $(-1)^k$. For two families $(A_i)_{i\in I}$ and $(B_j)_{j\in I}$ of $R$-modules, write $A=\bigoplus_i A_i$ and $B=\bigoplus_j B_j$ for their external direct sums, with canonical inclusions $u_i:A_i\to A$ and $v_j:B_j\to B$. The graded commutor $c:A\otimes_R B\to B\otimes_R A$ satisfies $c(u_i(a)\otimes v_j(b))=(-1)^{ji}\,\bigl(v_j(b)\otimes u_i(a)\bigr)$ for $a\in A_i$ and $b\in B_j$; the sign acts by identity or negation.

## Idea

For the usual integer parity the sign is negative only if both factors are odd. Ordinary tensor symmetry would miss precisely that case.

## Statements

- [The grading sign in the commutor](the-grading-sign-in-the-commutor.md) (`TensorProduct.gradedComm_of_tmul_of`)
