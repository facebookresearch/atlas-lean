# Dwork’s criterion for big Witt ghost coordinates

Let $S$ be a truncation set and $A$ a commutative ring with identity. For each prime $p\in S$, suppose there is a unital ring endomorphism $\phi_p:A\to A$ such that $\phi_p(b)-b^p\in pA$ for every $b\in A$. A family $(x_n)_{n\in S}$ of elements of $A$ has the form $x_n=\sum_{d\mid n}d\,a_d^{n/d}$ for all $n\in S$, for some family $(a_d)_{d\in S}$ in $A$, if and only if

$$x_n-\phi_p(x_{n/p})\in p^{v_p(n)}A$$

for every $n\in S$ and every prime divisor $p$ of $n$. The sum is over positive divisors of $n$, and $v_p(n)$ is the largest nonnegative integer $k$ for which $p^k$ divides $n$.

## Depends on

- [Truncation sets for big Witt vectors](witt-truncation-set.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

None.

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* 214 (2015), no. 1, 135–207, DOI 10.1007/s11511-015-0124-y; arXiv:1006.3125v3, §1, Lemma 1.1, pp. 6–7.
