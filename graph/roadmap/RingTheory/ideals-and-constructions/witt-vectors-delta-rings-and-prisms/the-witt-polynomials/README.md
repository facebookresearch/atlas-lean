# The Witt polynomials

Fix a natural number $p$ and a commutative ring $R$. For a natural number $n$, the $n$th Witt polynomial in commuting indeterminates $X_0,X_1,\ldots$ over $R$ is $\sum_{i=0}^{n}p^i X_i^{p^{n-i}}$, where the coefficients $p^i$ are viewed in $R$. The formula requires no primality assumption on $p$ and zeroth powers are one. Writing $W_n$ for this polynomial, $W_0=X_0$ for every $p$. For $p=0$ and $n>0$, $W_n=1$; for $p=1$, $W_n=X_0+\cdots+X_n$.

## Idea

The newest variable occurs in the term $p^n X_n$. If its coefficient vanishes in $R$, the polynomial does not depend on $X_n$ at all; this happens, for example, when $p$ is prime, $R$ has characteristic $p$, and $n>0$.

## Statements

- [The Witt polynomials (`wittPolynomial`)](the-witt-polynomials.md).
