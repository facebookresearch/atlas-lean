# Order of a permutation centralizer

Let $X$ be a finite set with decidable equality, let $n=|X|$, and let $g$ be a permutation of $X$. Let $M$ be the multiset of lengths of the cycles of $g$ of length at least two, and let $D$ be the set of distinct lengths in $M$. For $1\le j\le n$, let $a_j$ count the cycles of length $j$, counting each fixed point as a cycle of length one. The centralizer $C_{\operatorname{Sym}(X)}(g)$, the group of permutations commuting with $g$, has order

$$
|C_{\operatorname{Sym}(X)}(g)|=
\left(n-\sum_{\ell\in M}\ell\right)!\,
\left(\prod_{\ell\in M}\ell\right)\,
\prod_{j\in D} a_j!.
$$

The sum and product over $M$ count repetitions, so $n-\sum_{\ell\in M}\ell$ is the number of fixed points. That is,

$$
|C_{\operatorname{Sym}(X)}(g)|=\prod_{j=1}^{n} j^{a_j}a_j!.
$$

An empty product is $1$.

## Sources

Source: MIT OpenCourseWare, [*Algebra I Student Notes*, Lecture 21](https://ocw.mit.edu/courses/res-18-011-algebra-i-student-notes-fall-2021/mit18_701f21_lec21.pdf), Fall 2021, Example 21.9, p. 103 (the count for each cycle length, including the fixed points).

Source: P. Etingof et al., *Introduction to Representation Theory*, Student Mathematical Library 59, AMS (2011), §5.14, notation on p. 116 and proof of Theorem 5.14.3, p. 117. (not read; unverified)

Source: The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Equiv.Perm.nat_card_centralizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Centralizer.lean#L638 "Equiv.Perm.nat_card_centralizer"). The declaration gives the fixed-point factorial, the product of the nontrivial cycle lengths, and one multiplicity factorial for each distinct nontrivial length.
