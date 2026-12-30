# Multiplication is injective on two subgroups with trivial intersection

Let $H$ and $K$ be [subgroups](../subgroup.md) of a group $G$ with $H\cap K=\{1\}$. Then the map

$$
H\times K\longrightarrow G,\qquad (h,k)\longmapsto hk
$$

is injective. In other words, every element of $HK=\{hk:h\in H,\ k\in K\}$ has a unique expression as a product in that order. Neither subgroup needs to be normal.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [trivial intersection of subgroups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Lattice.lean#L667-L669) and [`Subgroup.mul_injective_of_disjoint`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Lattice.lean#L685-L692).
