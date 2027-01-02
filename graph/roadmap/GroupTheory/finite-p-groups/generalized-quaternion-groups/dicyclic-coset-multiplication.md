# Moving a cyclic power past the dicyclic coset generator

Let $m$ be a nonnegative integer and put $R=\mathbb Z/(2m)\mathbb Z$,
with $R=\mathbb Z$ when $m=0$. In the dicyclic group of parameter $m$,
write $x^i$ and $yx^i$ for the elements indexed by $i$ in the first and
second copies of $R$, respectively.
For all $i,j\in R$,

$$
x^i(yx^j)=yx^{j-i}.
$$

## Sources

- The mathlib Community, *mathlib4*, [`QuaternionGroup.a_mul_xa`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L117-L118), with the [two families of elements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L46-L53).
