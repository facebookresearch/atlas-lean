# Lucas recursion for polynomial coefficients

For an integer polynomial $f$, a prime $p$,
and nonnegative integers $m,n$, the coefficient of $X^m$ in $f^n$ is congruent modulo $p$
to the sum over $pt+r=m$ of the coefficient of $X^t$ in $f^{\lfloor n/p\rfloor}$ times
the coefficient of $X^r$ in $f^{n\bmod p}$.

## Sources

- A. Granville, [*Binomial coefficients modulo prime powers*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville-ocr.pdf), §6, pp. 14–15.
