# Orthogonal left multiplication preserves quaternion denominators

Let $H$ be the rational quaternion algebra with ordered basis $1,i,j,k$,
where $i^2=j^2=-1$ and $ij=-ji=k$. For $q\in H$, let $L(q)$ be the rational
$4\times 4$ matrix of $x\mapsto qx$ in this basis, acting on column vectors.
Write $N(q)$ for the sum of the squares of the four coordinates of $q$.

On the quaternions of norm $N(q)=1$, the map $L$ is injective, sends $1$ to
$I_4$ and satisfies

$$
L(qr)=L(q)L(r),\qquad L(q)^{\mathsf T}L(q)=L(q)L(q)^{\mathsf T}=I_4
$$

for all $q,r$ of norm one. Each row and each column of $L(q)$ has the same
least common denominator as the four coordinates of $q$.

## Depends on

- [Reduced norm of a quaternion](../../../Algebra/not-yet-classified/class-set-hecke/nrd.md)
- [Regular representation in basis coordinates](../../bases-and-dimension/division-ring-scalar-change/regular-representation-with-basis.md)
- [Unitary matrices](is-unitary-between.md)

## Proof depends on

- [Injectivity of the regular representation](../../bases-and-dimension/division-ring-scalar-change/regular-representation-with-basis-inject.md)
- [Entries of the regular matrix](../../bases-and-dimension/division-ring-scalar-change/regular-representation-with-basis-apply.md)
- [Multiplicativity of the quaternion norm](../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/multiplicativity-of-the-symbol-algebra-norm.md)

## Expansion

Give the four columns of $L(q)$ and their Gram matrix for arbitrary $q\in H$,
without the norm-one assumption.

## Sources

- The denominator-preserving representation is derived here. For the multiplication and norm conventions: the mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Mathlib/Algebra/Quaternion.lean`, `QuaternionAlgebra.mk_mul_mk` (lines 306–313), `Quaternion` (lines 684–685) and `Quaternion.normSq_def'` (lines 1018–1020).
