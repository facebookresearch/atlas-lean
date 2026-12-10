# Helly's theorem

Let $\mathbb{k}$ be a linearly ordered field and $E$ a vector space over $\mathbb{k}$ of finite dimension $d$. If finitely many convex subsets of $E$, at least $d + 1$ of them, are such that every $d + 1$ of them have a common point, then all of them have a common point.

## Idea

Radon used his theorem to prove Helly's, and the proof in Mathlib follows this route: it goes by induction on the number $n$ of sets, using [Radon's theorem](radon-partition.md). For $n \ge d + 2$ sets, choose for each index $i$ a point $x_i$ common to all the sets but the $i$-th. These $n \ge d + 2$ points of a $d$-dimensional space are affinely dependent, so they split into two groups whose convex hulls meet; a common point lies in every set, since each set contains all the points of one of the two groups and is convex. For infinite families the conclusion can fail, as the intervals $(0, 1/n)$ of $\mathbb{R}$ for integers $n \ge 1$ show (the example in the documentation of the Mathlib module `Mathlib.Analysis.Convex.Radon`), but it holds for [compact convex sets in a Hausdorff topology](helly-theorem-compact.md).

## Statements

- [Helly's theorem](helly-theorem.md)
- [Helly's theorem for subfamilies of at most d + 1 sets](helly-theorem-at-most-d-plus-one.md): the same conclusion from subfamilies of every size up to $d + 1$, with no lower bound on the number of sets; it yields the main statement
- [Helly's theorem for compact convex sets](helly-theorem-compact.md): the form for arbitrary families of compact convex sets
- [Helly's theorem for compact convex sets and subfamilies of at most d + 1 sets](helly-theorem-compact-at-most-d-plus-one.md): the compact form with subfamilies of every size up to $d + 1$
- [Radon's theorem](radon-partition.md): affinely dependent points split into two groups whose convex hulls meet; used in the proof

## In Mathlib

- [Helly's theorem for a finite set of convex sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Radon.lean#L176 "Convex.helly_theorem_set"), the main statement with the sets themselves in place of an indexed family.
- [Helly's theorem for a finite set of convex sets and subsets of at most d + 1 of them](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Radon.lean#L160 "Convex.helly_theorem_set'").
- [Helly's theorem for a set of compact convex sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Radon.lean#L265 "Convex.helly_theorem_set_compact").
- [Helly's theorem for a set of compact convex sets and subsets of at most d + 1 of them](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Radon.lean#L243 "Convex.helly_theorem_set_compact'").
- [$n + 2$ points span an affine subspace of dimension at most $n$ exactly when they are affinely dependent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/FiniteDimensional.lean#L322 "finrank_vectorSpan_le_iff_not_affineIndependent"), so that any $d + 2$ points of a $d$-dimensional space satisfy the hypothesis of Radon's theorem.

## Sources

- I. Bárány and G. Kalai, Helly-type problems, *Bulletin of the American Mathematical Society* 59 (2022), no. 4, 471–502, DOI 10.1090/bull/1753 (arXiv:2108.08804v2): Section 1 states Helly's theorem and Radon's theorem (the case $r = 2$ of Tverberg's theorem) for convex sets and points of $\mathbb{R}^d$, and recalls that Radon used his theorem to prove Helly's. The forms over an arbitrary linearly ordered field, for arbitrary index sets and for compact families are those of the Mathlib declarations credited by the statement pages.
