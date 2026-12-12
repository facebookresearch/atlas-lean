# Clearing a root denominator in a localization

Let $A$ be a commutative ring with identity, $M$ a multiplicative submonoid of $A$, and $S$ a localization of $A$ at $M$, with structure map $\iota:A\to S$. Let $p\in A[X]$, $r\in A$ and $s\in M$. Write $p_S$ for the polynomial obtained by applying $\iota$ to its coefficients. Form $q\in A[X]$ by replacing each nonzero coefficient $a_i$ of $p$ by $a_i s^{d-i}$ in the same degree $i$, where $d$ is the degree of $p$ when $p\ne0$; for $p=0$, put $q=0$. Then

$$p_S\bigl(\iota(r)\,\iota(s)^{-1}\bigr)=0\quad\Longrightarrow\quad q_S\bigl(\iota(r)\bigr)=0.$$

The conclusion is an equality **in the localization**. The denominator is inverted there; it need not have been a nonzerodivisor in $A$, and $A$ need not be a domain.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [scaleRoots_aeval_eq_zero_of_aeval_mk'_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L41 "scaleRoots_aeval_eq_zero_of_aeval_mk'_eq_zero").
