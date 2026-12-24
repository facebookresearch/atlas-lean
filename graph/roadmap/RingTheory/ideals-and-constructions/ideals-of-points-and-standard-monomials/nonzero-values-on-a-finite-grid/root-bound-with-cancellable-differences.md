# The root bound for a set with cancellable differences

**Lemma (Bishnoi–Clark–Potukuchi–Schmitt, §3.2, base case).** Let $R$ be a commutative ring with identity and $S\subset R$ a finite nonempty set. Assume that for distinct $u,v\in S$ and any $r\in R$, $(u-v)r=0$ implies $r=0$. For every nonzero polynomial $p\in R[t]$,

$$
\bigl|\{u\in S:p(u)=0\}\bigr|\le\deg p.
$$

## Proof

For a root $u\in S$, division by the monic polynomial $t-u$ gives $p=(t-u)q$. At each other root $v\in S$, the equality $(v-u)q(v)=0$ forces $q(v)=0$. Removing the roots in succession therefore exhibits a monic divisor of $p$ whose degree is the number of roots in $S$. Multiplication by a monic polynomial adds its degree to that of the nonzero quotient.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Nonzero zero divisors](../../zero-divisor-graph/vertex.md)

## Related results

- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://doi.org/10.1017/S0963548317000566), *Combinatorics, Probability and Computing* 27 (2018), 310–333. [arXiv:1508.06020v2](https://arxiv.org/abs/1508.06020v2), §3.2, base case of the proof of Theorem 1.2, p. 8.
