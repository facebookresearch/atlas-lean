# Permanent of a square matrix

Let $n$ be a finite type with decidable equality and let $R$ be a commutative semiring. The *permanent* of an $n \times n$ matrix $M$ with entries in $R$ is

$$
\operatorname{permanent}(M) = \sum_{\sigma \in \operatorname{Perm}(n)} \prod_{i \in n} M_{\sigma(i), i},
$$

where $\operatorname{Perm}(n)$ is the group of bijections of $n$. In a commutative semiring this coincides with $\sum_{\sigma \in \operatorname{Perm}(n)} \prod_{i \in n} M_{i, \sigma(i)}$ (`Matrix.permanent_transpose`). In the degenerate case where $n$ is empty, the unique permutation is the identity and the empty product is $1$, so $\operatorname{permanent}(M) = 1$.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Matrix.permanent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Permanent.lean#L32 "Matrix.permanent"), [`Matrix.permanent_isEmpty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Permanent.lean#L48 "Matrix.permanent_isEmpty"), and [`Matrix.permanent_transpose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Permanent.lean#L73 "Matrix.permanent_transpose").
- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.1, Definition 2.1, p. 9 (for integer matrices, written $\sum_{\sigma} \prod_{i=1}^n a_{i, \sigma(i)}$).
