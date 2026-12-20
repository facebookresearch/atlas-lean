# One-way prediction bias for uniform binary inner product

Alice holds a uniform subset $S$ of $n$ coordinates. Independently, Bob holds a uniform sign
vector $x$. Their target is the parity $\chi_S(x)$, the product of the signs indexed by $S$.
Fix a finite nonempty message alphabet $M$ and a sign-valued receiver table for each message.
For any deterministic encoder, the signed prediction bias (twice the success probability
minus one) is the mean over $S$ of the $S$-Fourier coefficient of its chosen table. Its
square is at most $|M|/2^n$. An encoder choosing a largest coefficient for each $S$ attains
the maximum bias, the mean of those maxima, for these fixed receiver tables.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
