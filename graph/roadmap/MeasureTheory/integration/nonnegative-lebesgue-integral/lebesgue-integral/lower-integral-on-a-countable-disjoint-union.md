# Lower integral on a countable disjoint union

Let $(X,\mathcal S,\mu)$ be a measure space, $I$ a countable index set, and $(A_i)_{i\in I}$ pairwise disjoint members of $\mathcal S$. For any $g:X\to[0,\infty]$,

$$
\int_{\bigcup_{i\in I}A_i}^{-}g\,d\mu
=\sum_{i\in I}\int_{A_i}^{-}g\,d\mu.
$$

Each integral is the lower integral for the restriction of $\mu$ to the indicated set. No measurability of $g$ or finiteness of the integrals is assumed. The sum is in $[0,\infty]$ and is zero for an empty index set.

## Sources

- Mathlib, [`MeasureTheory.lintegral_iUnion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean#L596-L599), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
