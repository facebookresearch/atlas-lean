# Dwork’s congruence criterion for ghost coordinates

Let $A$ be a commutative ring with identity and let $S$ be a set of positive integers closed under taking positive divisors; $S$ may be empty. For each prime $p\in S$, suppose there is an identity-preserving ring endomorphism $\phi_p$ of $A$ such that $\phi_p(a)-a^p\in pA$ for every $a\in A$. Write $v_p(n)$ for the largest nonnegative integer $r$ such that $p^r$ divides $n$. For a family $(x_n)_{n\in S}$ of elements of $A$, there is a family $(a_d)_{d\in S}$ satisfying $x_n=\sum_{d\mid n} d\,a_d^{n/d}$ for every $n\in S$ if and only if $x_n-\phi_p(x_{n/p})\in p^{v_p(n)}A$ for every prime $p\in S$ and every $n\in S$ divisible by $p$. The sum is over positive divisors, and $kA$ denotes the set of integer multiples $ka$ for $a\in A$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

None.

## Sources

- Lars Hesselholt, The big de Rham–Witt complex, Acta Mathematica 214 (2015), no. 1, 135–207, doi:10.1007/s11511-015-0124-y; arXiv:1006.3125v3, §1, Lemma 1.1 and its proof, pp. 6–7.
