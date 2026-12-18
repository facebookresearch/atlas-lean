# An algebra denominator as a generator of a scalar ideal

Let $R$ be a commutative ring with identity in which every ideal is principal, and let $S$ be a commutative $R$-algebra with structure map $\iota:R\to S$. For $x\in S$, form the ideal of $R$

$$I_x=\{r\in R : \iota(r)x\text{ is integral over }R\}.$$

The **denominator** $d_R(x)$ is a chosen generator of $I_x$. Equivalently, the ideal used in the definition is the colon of the integral closure of $R$ in $S$, viewed as an $R$-submodule of $S$, by the singleton $\{x\}$. The definition does not assume that $x$ is algebraic or that $R$ is a domain.

## Sources

- Deepesh Singhal and Yuxin Lin, [*Primes in denominators of algebraic numbers*](https://arxiv.org/pdf/2211.13822v2), arXiv:2211.13822v2 (15 December 2022), §1, paragraph immediately before Theorem 1.12, p. 4, for the ideal of clearing multipliers in the algebraic integers and its contraction to the ordinary integers. The pinned denominator is a generator in the given principal ideal base ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.denominator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Denominator.lean#L46 "Algebra.denominator").
