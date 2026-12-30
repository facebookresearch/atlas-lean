# Lower bound on the size of every finite generating set of a free product

Let $A$ and $B$ be [finitely generated groups](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md). Write $r(G)$ for the [least size of a generating set](rank-of-a-finitely-generated-group.md) of a finitely generated group $G$. Every finite [generating set](../../group-basics/generated-subgroup.md) $S$ of the [free product](free-product.md) $A\ast B$ satisfies

$$
r(A)+r(B)\le |S|.
$$

Either or both factors may be trivial, with rank zero.

## Sources

- The lower bound is one direction of the Grushko–Neumann rank formula: Makarand Sarnobat, *Grushko’s Theorem on free products, a Topological Proof*, March 2014, [advisor-hosted thesis](https://sites.iiserpune.ac.in/~tejas/Etc/Makarand.pdf), Introduction (not read; unverified), quoting and explaining J. R. Stallings, *A topological proof of Grushko’s theorem on free products*, Math. Z. 90 (1965), 1–8, [doi:10.1007/BF01112046](https://doi.org/10.1007/BF01112046) (not read; unverified).
- For the rank convention only: Mathlib, [`Group.rank_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Rank.lean#L44 "Group.rank_le") and [`Group.rank_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Rank.lean#L49 "Group.rank_eq_zero").
