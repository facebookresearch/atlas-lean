# When the Jacobi symbol vanishes

For an integer $a$ and a nonzero natural denominator $b$, the Jacobi symbol $(a/b)$ (the product of the Legendre symbols for the prime factors of $b$, counted with multiplicity) is zero if and only if $\gcd(a,b)\ne1$. At the prime $2$ the factor is taken to be $0$ when $a$ is even and $1$ when $a$ is odd, so the statement also covers even $b$.

## Idea

In the prime-factor product defining the symbol, one zero factor suffices. Its prime divides the numerator as well as the denominator.

## Statements

- [The coprimality test for a zero symbol](the-coprimality-test-for-a-zero-symbol.md) — `jacobiSym.eq_zero_iff_not_coprime`.
