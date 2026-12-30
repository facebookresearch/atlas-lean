# Multiple transitivity of the alternating group

Let $X$ be a finite set with decidable equality, let $n=|X|$, and put $k=\max\{n-2,0\}$. The [alternating group](../../../permutation-groups/symmetric-groups/alternating-group.md) $A_X$ acts [transitively on ordered $k$-tuples of distinct points](../../../permutation-groups/finite-permutation-groups/multiply-transitive-groups/transitivity-on-tuples.md): given two such tuples $(x_1,\ldots,x_k)$ and $(y_1,\ldots,y_k)$, there is an even permutation $g$ of $X$ with $g(x_i)=y_i$ for every $i$. When $n\le 2$, both tuples are empty.

## Sources

- The mathlib Community, *mathlib4*, [`alternatingGroup.isMultiplyPretransitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultipleTransitivity.lean#L571-L597 "alternatingGroup.isMultiplyPretransitive").
- For $n\ge 3$: P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s text of 23 February 2016, §5.2, example before Lemma 5.2.2, p. 77.
