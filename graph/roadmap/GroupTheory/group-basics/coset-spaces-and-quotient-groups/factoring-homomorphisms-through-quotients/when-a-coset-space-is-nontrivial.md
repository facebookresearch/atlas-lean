# When a coset space is nontrivial

Let $G$ be a group and $N$ a subgroup of $G$. Write $G/N$ for the set of left cosets $gN=\{gn:n\in N\}$ with $g\in G$. Then

$$
G/N\text{ has at least two distinct elements}\quad\Longleftrightarrow\quad N\ne G.
$$

The subgroup need not be normal, and the set of cosets need not be finite. For $N=G$ there is just one coset, including when $G$ is the trivial group.

## Sources

- Mathlib, [`QuotientGroup.nontrivial_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/QuotientGroup/Defs.lean#L54-L55), with the [subgroup assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/QuotientGroup/Defs.lean#L37-L39) and the [left-coset convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coset/Defs.lean#L90-L95).
