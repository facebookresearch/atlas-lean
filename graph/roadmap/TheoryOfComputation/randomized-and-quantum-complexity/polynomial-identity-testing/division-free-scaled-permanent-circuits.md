# Division-free scaled arithmetic circuits for the permanent

Suppose there is a family of polynomial-size arithmetic circuits over $\mathbb{Q}$ with divisions that compute the permanent $\mathrm{Perm}_n$ of $n \times n$ integer matrices. Then there is a family of pairs $(C_1^n, C_2^n)$ of polynomial-size division-free arithmetic circuits over $\mathbb{Z}$ such that, for every $n \ge 1$, $C_2^n$ (which has no input variables) computes a nonzero integer constant $c \ne 0$, and $C_1^n \equiv c\,\mathrm{Perm}_n$ over all $n \times n$ integer matrices.

## Depends on

- [Polynomial identity testing problems (ACIT, AFIT, SDIT, and hitting sets)](polynomial-identity-testing-problems.md)
- [Permanent of an encoded 0-1 matrix](../../counting-complexity/complexity-of-the-permanent/perm-fun.md): the permanent formula restricted to 0-1 matrices; here $\mathrm{Perm}_n$ is taken over integer matrices

## Proof depends on

- [Degree bound for arithmetic circuits and formulas](circuit-and-formula-degree-bound.md): bounds the degree of the denominator polynomial $g$ obtained by tracking numerator and denominator pairs across gates of a size-$s$ circuit over $\mathbb{Q}$ with divisions by $2^{\mathrm{poly}(s)}$
- [Schwartz–Zippel lemma](schwartz-zippel-lemma.md): guarantees an integer tuple $\vec{a}$ of bit-length $\mathrm{poly}(s)$ at which $g(\vec{a}) \ne 0$, so the circuit is defined at $\vec{a}$
- [Strassen's division elimination for arithmetic circuits](strassen-division-elimination.md): applied at $\vec{a}$ with degree $n = \deg(\mathrm{Perm}_n)$, eliminates variable-dependent divisions in size $\mathrm{poly}(n)$, after which tracking integer numerators and denominators yields $(C_1^n, C_2^n)$

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §3.2, Corollary 3.9, pp. 20–21.
