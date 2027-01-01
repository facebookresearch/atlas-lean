# Injective homomorphisms preserve and reflect subgroup membership

Let $G$ and $N$ be groups, let $f:G\to N$ be an injective [group homomorphism](../../semigroups-and-monoids/group-homomorphism.md), and let $K$ be a [subgroup](../subgroup.md) of $G$. Write $f(K)=\{f(y):y\in K\}$ for its image subgroup in $N$. For every $x\in G$,

$$
f(x)\in f(K)\quad\Longleftrightarrow\quad x\in K.
$$

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [image of a subgroup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Map.lean#L108-L121) and [`Subgroup.mem_map_iff_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Map.lean#L162-L164).
