# The coprimality test for a zero symbol

For an integer $a$ and a nonzero natural denominator $b$, the Jacobi symbol $(a/b)$ (the product of the Legendre symbols for the prime factors of $b$, counted with multiplicity) is zero if and only if $\gcd(a,b)\ne1$. At the prime $2$ the factor is taken to be $0$ when $a$ is even and $1$ when $a$ is odd, so the statement also covers even $b$.

Source: Mathlib, [JacobiSymbol, line 161](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/JacobiSymbol.lean#L161 "jacobiSym.eq_zero_iff_not_coprime").
