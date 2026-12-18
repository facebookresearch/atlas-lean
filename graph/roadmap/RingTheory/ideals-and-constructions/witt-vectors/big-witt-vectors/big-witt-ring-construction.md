# Existence and uniqueness of the functorial big Witt ring

Fix a set $S$ of positive integers closed under taking positive divisors, allowing $S=\varnothing$. For each commutative ring $A$ with identity, write $A^S$ for the set of $S$-indexed families in $A$. There is a unique family of commutative ring structures with identity $W_S(A)$ on these sets, as $A$ varies, with the following properties. Every identity-preserving ring homomorphism $f:A\to B$ induces a ring homomorphism $W_S(A)\to W_S(B)$ by applying $f$ to each entry. For each $A$, the ghost map $w_A:W_S(A)\to A^S$ is a ring homomorphism into the ring with coordinatewise operations, where

$$w_A((a_d)_{d\in S})_n=\sum_{d\mid n}d\,a_d^{n/d}\qquad(n\in S).$$

The sum runs over the positive divisors of $n$. All ring homomorphisms here preserve the multiplicative identity.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- [Dwork’s congruence criterion for ghost coordinates](ghost-image-congruences.md)

## Sources

- Lars Hesselholt, The big de Rham–Witt complex, Acta Mathematica 214 (2015), no. 1, 135–207, doi:10.1007/s11511-015-0124-y; arXiv:1006.3125v3, §1, definition of the ghost map and Proposition 1.2 with proof, pp. 6–7.
