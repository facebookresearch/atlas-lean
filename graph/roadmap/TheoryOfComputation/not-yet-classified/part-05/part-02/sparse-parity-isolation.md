# Exact extraction of one coefficient from a supplied sparse spectrum

Suppose all nonzero parity coefficients of a real table on the uniform $n$-bit sign cube
lie in a known family $F$ of fewer than $2^{k+1}$ frequencies. For any chosen $S\in F$
there exist $k$ sign words whose parity responses distinguish $S$ from every other member
of $F$. At the $2^k$ products of subcollections of those words (multiplicities retained,
empty product all positive), average the table value times the $S$-parity. This average
is exactly $\hat f(S)$. The words may depend on $F$ and $S$, not on the table values.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 3.32(a–b), p. 89, asks about retaining a coefficient under a restriction and about granularity; Theorem 6.43, p. 159, concerns exact learning of sparse sign functions. The finite extraction certificate for a real table with supplied support is proved here.
