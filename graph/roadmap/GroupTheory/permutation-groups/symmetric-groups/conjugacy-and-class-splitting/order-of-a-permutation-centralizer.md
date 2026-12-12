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

Source: P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, AMS (2011), §5.14, notation on p. 116 and the proof of Theorem 5.14.3, p. 117 (order in terms of all cycle multiplicities).

Source: The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Equiv.Perm.nat_card_centralizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Centralizer.lean#L638 "Equiv.Perm.nat_card_centralizer"). The declaration separates the factorial of the number of fixed points from the factors for nontrivial cycles.
