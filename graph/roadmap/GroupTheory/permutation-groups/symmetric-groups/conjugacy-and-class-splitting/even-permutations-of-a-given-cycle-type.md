# Number of even permutations of a given cycle type

Let $X$ be a finite set with decidable equality and let $n=|X|$. The cycle type of a permutation of $X$ is the multiset of lengths of its disjoint cycles of length at least two. Fixed points do not contribute.

Let $m$ be any finite multiset of natural numbers. Write $s$ for the sum of its entries, $k$ for their number with multiplicity, $D$ for the set of distinct entries and $c_j$ for the multiplicity of $j$ in $m$.

If $s\le n$, every entry of $m$ is at least two and $s+k$ is even, the number of even permutations of $X$ with cycle type $m$ is

$$
\frac{n!}{(n-s)!\displaystyle\prod_{j\in D} j^{c_j}\,c_j!}.
$$

Otherwise the number is zero. An empty sum is zero and an empty product is one.

## Sources

Mathlib, [`AlternatingGroup.card_of_cycleType`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating/Centralizer.lean#L99-L107 "AlternatingGroup.card_of_cycleType"), with [the assumptions on the finite type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating/Centralizer.lean#L42) and the definition of [`Equiv.Perm.cycleType`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Type.lean#L49-L51 "Equiv.Perm.cycleType").
