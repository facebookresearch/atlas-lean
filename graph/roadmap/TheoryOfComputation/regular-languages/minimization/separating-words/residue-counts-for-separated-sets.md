# A residue class distinguishes two separated sets

For $n$ a positive integer, call a subset of $\{1,\ldots,n\}$ separated if its distinct elements are at least $n^{1/3}$ apart. There is an absolute constant $C>0$ such that, for every sufficiently large $n$ and all distinct such sets $A,B$, there are a prime $p$ and a residue $0\le i<p$ with

$$
\tfrac12 Cn^{1/3}(\log n)^6\le p\le Cn^{1/3}(\log n)^6
$$

for which $|\{a\in A:a\equiv i\pmod p\}|\ne |\{b\in B:b\equiv i\pmod p\}|$. Separation is required within each set, not between the two sets.

## Depends on

None.

## Proof depends on

- [Moment separation for spaced subsets of an interval](moment-separation-for-spaced-sets.md)
- [Prime number theorem](../../../../NumberTheory/distribution-of-primes/prime-number-theorem/prime-number-theorem/prime-number-theorem.md)

## Sources

- Z. Chase, [“Separating words and trace reconstruction”](https://doi.org/10.1145/3406325.3451118), STOC 2021, pp. 21–31; [“A new upper bound for separating words”](https://arxiv.org/abs/2007.12097v3), Theorem 2 in §§4–5 of the author version (the explicit prime interval).
