# Order of a permutation centralizer

Let $X$ be a finite set with decidable equality, let $n=|X|$, and let $g$ be a permutation of $X$. If $a_j$ counts its cycles of length $j$, including fixed points for $j=1$, then

$$
|C_{\operatorname{Sym}(X)}(g)|=\prod_{\substack{1\le j\le n\\a_j>0}} j^{a_j}a_j!.
$$

Here $C_{\operatorname{Sym}(X)}(g)$ is the group of permutations commuting with $g$. The empty product is interpreted as $1$.

## Sources

Source: P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, AMS (2011), §5.14, notation on p. 116 and the proof of Theorem 5.14.3, p. 117 (order in terms of all cycle multiplicities).

Source: The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Equiv.Perm.nat_card_centralizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Centralizer.lean#L638 "Equiv.Perm.nat_card_centralizer"). The declaration separates the factorial of the number of fixed points from the factors for nontrivial cycles.
