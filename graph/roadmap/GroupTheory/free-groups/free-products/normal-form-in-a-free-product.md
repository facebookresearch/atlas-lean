# Normal form in a free product

Let $(M_i)_{i\in I}$ be a family of monoids, and let $\ast_{i\in I}M_i$ be their [free product](free-product.md). A *reduced word* is a finite sequence $(i_1,m_1),\ldots,(i_n,m_n)$ of letters, with $n\ge0$, $i_k\in I$ and $m_k\in M_{i_k}$, in which no $m_k$ is the identity of $M_{i_k}$ and neighbouring letters come from different factors: $i_k\ne i_{k+1}$ for $1\le k<n$.

Every element of $\ast_{i\in I}M_i$ is the product $m_1\cdots m_n$ of exactly one reduced word, its **normal form**. In other words, sending a reduced word to its product is a bijection from the set of reduced words onto the free product. The empty word corresponds to the identity.

## Sources

- Mathlib, [`Monoid.CoprodI.Word.equiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L591-L601 "Monoid.CoprodI.Word.equiv"), for the reduced words [`Monoid.CoprodI.Word`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L102-L112 "Monoid.CoprodI.Word") and their products [`Monoid.CoprodI.Word.prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L274-L276 "Monoid.CoprodI.Word.prod").
