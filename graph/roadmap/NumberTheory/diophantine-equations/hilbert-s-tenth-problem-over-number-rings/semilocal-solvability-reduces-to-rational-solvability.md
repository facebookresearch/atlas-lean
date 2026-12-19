# Solvability over a semilocal subring reduces to solvability over the rationals

**Corollary (Miller, Corollary 2.2).** Let $A$ be a finite set of primes, and let $S_A$ be the subring of $\mathbb Q$ consisting of rationals whose reduced denominators are divisible by none of the primes in $A$. For each $p\in A$, take a polynomial $g_p(Z,X_1,X_2,X_3)$ with rational coefficients such that, for every $z\in\mathbb Q$, the equation $g_p(z,X_1,X_2,X_3)=0$ has a solution in $\mathbb Q^3$ if and only if the reduced denominator of $z$ is not divisible by $p$. Let $n\ge 1$ be an integer and let $f(Z_1,\ldots,Z_n)$ be a polynomial with integer coefficients. Then $f=0$ has a solution in $S_A$ if and only if the following equation has a solution in $\mathbb Q$:

$$
f(Z_1,\ldots,Z_n)^2 + \sum_{p\in A}\sum_{j=1}^n g_p(Z_j,X_{1,j,p},X_{2,j,p},X_{3,j,p})^2 = 0.
$$

All auxiliary variables $X_{i,j,p}$, indexed by $i\in\{1,2,3\}$, $1\le j\le n$, and $p\in A$, are pairwise distinct and distinct from $Z_1,\ldots,Z_n$. The squares force every summand to vanish, so the rational witnesses enforce the denominator restriction separately on each coordinate of a zero of $f$. Conversely, at a zero of $f$ in $S_A$, the witnesses for each coordinate and prime can be chosen independently.

## Depends on

- [Integrality at one prime is Diophantine over the rationals](prime-integrality-is-diophantine-over-q.md)

## Sources

- Russell Miller, *HTP-complete rings of rational numbers*, J. Symbolic Logic 87 (2022), no. 1, 252–272, https://doi.org/10.1017/jsl.2021.96. [arXiv:1907.03147v2](https://arxiv.org/pdf/1907.03147v2), Section 2, Proposition 2.1 and Corollary 2.2 (p. 3).
