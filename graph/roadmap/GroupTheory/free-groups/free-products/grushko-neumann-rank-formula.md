# Grushko–Neumann rank formula

Let $A$ and $B$ be [finitely generated](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Finiteness.lean#L745 "Group.FG") groups, and for a finitely generated group $G$ write $r(G)$ for its [rank](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Rank.lean#L36 "Group.rank"), the least size of a generating set of $G$. Then their [free product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L97 "Monoid.CoprodI") $A \ast B$ is finitely generated and

$$r(A \ast B) = r(A) + r(B).$$

## Depends on

- [Free product of monoids and groups](free-product.md)
- [Rank of a subgroup](../subgroups-of-free-groups/inert-and-compressed-subgroups-of-free-groups/subgroup-rank.md)

## Proof depends on

- [Grushko's theorem](grushko-theorem.md)

## Expansion

Link rank invariance of free groups and prove both generator-count inequalities, allowing the trivial factors of rank zero.

## Sources

- Makarand Sarnobat, *Grushko’s Theorem on free products, a Topological Proof*, March 2014, [advisor-hosted thesis](https://sites.iiserpune.ac.in/~tejas/Etc/Makarand.pdf), Introduction, quoting and explaining J. R. Stallings, *A topological proof of Grushko’s theorem on free products*, Math. Z. 90 (1965), 1–8, [doi:10.1007/BF01112046](https://doi.org/10.1007/BF01112046).
