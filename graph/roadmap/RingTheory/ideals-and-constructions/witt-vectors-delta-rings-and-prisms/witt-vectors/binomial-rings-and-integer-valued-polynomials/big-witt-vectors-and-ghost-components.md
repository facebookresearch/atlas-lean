# Big Witt vectors and their ghost components

A *truncation set* is a subset $S$ of the positive integers, possibly empty, that contains every positive divisor of each of its elements. Fix a truncation set $S$ and a [commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) $A$. The big Witt vectors of $A$ for $S$ are the families $a = (a_n)_{n \in S}$ of elements of $A$, so that their set, also written $W_S(A)$, is $A^S$; the big Witt ring structure is a ring structure on this set. The *ghost components* of $a$ are

$$
w_n(a) = \sum_{e \mid n} e\, a_e^{n/e} \qquad (n \in S),
$$

the sum running over the positive divisors $e$ of $n$, and the *ghost map* sends $a$ to the family $(w_n(a))_{n \in S} \in A^S$. A ring homomorphism $f : A \to B$ acts on big Witt vectors coordinate by coordinate.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

None.

## Sources

- L. Hesselholt, *The big de Rham–Witt complex*, Acta Mathematica 214 (2015), 135–207, doi:10.1007/s11511-015-0124-y (not read; unverified); read in arXiv:1006.3125v3, <https://arxiv.org/abs/1006.3125v3>: §1, truncation sets, Witt components and ghost components, pp. 5–6.
