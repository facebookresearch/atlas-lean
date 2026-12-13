# Order of a permutation centralizer

Let $X$ be a finite set with decidable equality, let $n=|X|$, and let $g$ be a permutation of $X$. If $a_j$ counts its cycles of length $j$, including fixed points for $j=1$, then

$$
|C_{\operatorname{Sym}(X)}(g)|=\prod_{\substack{1\le j\le n\\a_j>0}} j^{a_j}a_j!.
$$

Here $C_{\operatorname{Sym}(X)}(g)$ is the group of permutations commuting with $g$. The empty product is interpreted as $1$.

## Sources

Source: MIT OpenCourseWare, [*Algebra I Student Notes*, Lecture 21](https://ocw.mit.edu/courses/res-18-011-algebra-i-student-notes-fall-2021/mit18_701f21_lec21.pdf), Fall 2021, Example 21.9, p. 103 (the count for each cycle length, including the fixed points).

Source: P. Etingof et al., *Introduction to Representation Theory*, Student Mathematical Library 59, AMS (2011), §5.14, notation on p. 116 and proof of Theorem 5.14.3, p. 117. (not read; unverified)

Source: The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Equiv.Perm.nat_card_centralizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Centralizer.lean#L638 "Equiv.Perm.nat_card_centralizer"). The declaration gives the fixed-point factorial, the product of the nontrivial cycle lengths, and one multiplicity factorial for each distinct nontrivial length.
