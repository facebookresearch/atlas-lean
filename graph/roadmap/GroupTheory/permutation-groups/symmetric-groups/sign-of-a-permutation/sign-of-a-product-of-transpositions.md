# The sign of a product of $k$ transpositions is $(-1)^k$

Let $X$ be a finite set, let $k \ge 0$, and let $t_1, \dots, t_k$ be [transpositions](../cycles-and-transpositions/transposition.md) of $X$, not necessarily distinct. Then the [sign](sign-of-a-permutation.md) of the product $t_1 t_2 \cdots t_k$ is $(-1)^k$. For $k = 0$ the product is the identity, of sign $1$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Corollary 4.27 and its proof, p. 67, for $X = \{1, \dots, n\}$: in a product of transpositions equal to $\sigma$, the number of factors is even or odd according as $\sigma$ is even or odd, and the proof writes this as $\operatorname{sign}(\sigma) = (-1)^{\#\text{transpositions}}$.
- Keith Conrad, *The sign of a permutation*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sign.pdf>, Theorem 2.1, p. 2, for $X = \{1, \dots, n\}$ with $n \ge 2$: the parity of the number of factors.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.sign_prod_list_swap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Sign.lean#L409 "Equiv.Perm.sign_prod_list_swap"), in `Mathlib.GroupTheory.Perm.Sign`.
