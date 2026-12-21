# Subgroup bounds for the minimum element order

Let $G$ be a group with identity $1$. For $g\in G$ of finite order, its order is the least positive integer $k$ with $g^k=1$. Let $m(G)$ be the minimum of these orders over $g\ne1$, with value $\infty$ if there is no such element. For any $n\in\mathbb N\cup\{\infty\}$, one has $n\le m(G)$ if and only if $n\le |H|$ for every finite subgroup $H\ne\{1\}$ of $G$. Here $|H|$ is its number of elements, and $\infty$ is greater than every natural number.

## Idea

A nonidentity element of finite order supplies a cyclic subgroup with exactly that many elements. In the other direction, choose a nonidentity element of a nontrivial finite subgroup: its cyclic subgroup cannot have more members than the subgroup containing it. These two comparisons explain why testing subgroups gives the same lower bounds.

## Statements

- [Lower bounds from finite subgroups](lower-bounds-from-finite-subgroups.md) — `Monoid.le_minOrder_iff_forall_subgroup`.

## In Mathlib

- [`Monoid.minOrder`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Order/Min.lean#L38 "Monoid.minOrder") defines the minimum using the orders of nonidentity elements of finite order.
