# Minimum Circuit Size Problem and its gap version

For each arity $n$, interpret a string
$T$ of length $2^n$ as the truth table in lexicographic order of a Boolean function $f$. In MCSP
one asks, given $(T,b)$, whether the minimum De Morgan gate count of $f$ is at most $b$. With a
fixed size bound $s$, membership in $\mathrm{MCSP}[s]$ means that this count is at most $s(n)$.
For $s_1(n)\le s_2(n)$, the yes and no sets of $\mathrm{Gap\text{-}MCSP}[s_1,s_2]$ consist of
tables of complexity at most $s_1(n)$ and strictly greater than $s_2(n)$, respectively; the
intermediate values are outside the promise.

## Sources

- V. Kabanets and J.-Y. Cai, *Circuit Minimization Problem*, STOC 2000, [doi:10.1145/335305.335314](https://doi.org/10.1145/335305.335314), §1 (MCSP); I. C. Oliveira, J. Pich and R. Santhanam, *Hardness Magnification near State-Of-The-Art Lower Bounds*, CCC 2019, [doi:10.4230/LIPIcs.CCC.2019.27](https://doi.org/10.4230/LIPIcs.CCC.2019.27), Definition 9 (the gap version, stated for $n\ge1$ and strictly separated bounds); the arity-zero table and equal bounds are this definition's extension.
