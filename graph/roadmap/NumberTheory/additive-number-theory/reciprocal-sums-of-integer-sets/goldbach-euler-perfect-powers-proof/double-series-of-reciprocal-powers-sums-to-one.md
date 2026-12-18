# The sum of 1/n^k over integers n, k ≥ 2 is 1

$$
\sum_{n\ge2}\sum_{k\ge2}\frac1{n^k}=\sum_{n\ge2}\frac1{n(n-1)}=1,
$$

the double series converging.

Proof: for $n\ge2$ the inner geometric series has sum
$n^{-2}/(1-n^{-1})=1/(n(n-1))$, and the outer series telescopes, since
$1/(n(n-1))=1/(n-1)-1/n$.

## Depends on

None.

## Sources

- Pelegrí Viader, Lluís Bibiloni and Jaume Paradís, *On a Series of Goldbach
  and Euler*, American Mathematical Monthly 113 (2006), 206–220,
  <https://doi.org/10.2307/27641889>, read in the authors' version
  <https://econ-papers.upf.edu/papers/776.pdf>, §5.1: the last two equalities
  of the displayed chain, and the remarks after it on the telescoping
  identity (9), $1/(n-1)=1/n+1/(n(n-1))$.
