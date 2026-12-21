# Lower bounds from finite subgroups

Let $G$ be a group with identity $1$. For $g\in G$ of finite order, its order is the least positive integer $k$ with $g^k=1$. Let $m(G)$ be the minimum of these orders over $g\ne1$, with value $\infty$ if there is no such element. For any $n\in\mathbb N\cup\{\infty\}$, one has $n\le m(G)$ if and only if $n\le |H|$ for every finite subgroup $H\ne\{1\}$ of $G$. Here $|H|$ is its number of elements, and $\infty$ is greater than every natural number.

Source: Mathlib, [`Monoid.le_minOrder_iff_forall_subgroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Order/Min.lean#L56 "Monoid.le_minOrder_iff_forall_subgroup").
