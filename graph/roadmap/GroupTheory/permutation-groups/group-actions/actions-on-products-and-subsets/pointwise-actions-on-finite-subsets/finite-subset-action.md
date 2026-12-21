# Action by finite sets of scalars

Let $M$ be a monoid acting on a set $X$, with decidable equality on both $M$ and $X$. The finite subsets of $M$ form a monoid under pairwise products, with identity $\{1\}$, and act on finite subsets of $X$. For finite subsets $A\subseteq M$ and $S\subseteq X$, the image of $S$ under $A$ consists of all $a\cdot x$ with $a\in A$ and $x\in S$, without repetitions. This action includes empty subsets.

Source: Mathlib, [`Finset.mulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Pointwise/Finset.lean#L85 "Finset.mulAction").
