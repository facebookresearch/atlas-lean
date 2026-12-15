# Which finite sums belong to a face?

Let $R$ be a partially ordered semiring with $0\le 1$. Assume that translation preserves its order, as does multiplication on either side by a nonnegative element. Let $M$ be a left $R$-module whose additive structure is an abelian group.

Let $F$ be a [face](recognising-one-pointed-cone-as-a-face-of-anothe.md) of a pointed cone $C$ in $M$. Take a finite index set $I$ and a family $(x_i)_{i\in I}$ with $x_i\in C$ for every $i$. Then

$$
\sum_{i\in I} x_i \in F \quad\Longleftrightarrow\quad x_i\in F\ \text{for every }i\in I.
$$

The index set may be empty, in which case the sum is $0$.

Source: Mathlib, [`PointedCone.IsFaceOf.sum_mem_iff_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Basic.lean#L128 "PointedCone.IsFaceOf.sum_mem_iff_mem").
