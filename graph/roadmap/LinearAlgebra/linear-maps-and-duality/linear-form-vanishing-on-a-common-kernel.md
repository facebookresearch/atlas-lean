# A linear form vanishing on a common kernel is a combination of the forms

Let $\mathbb F$ be a field, let $E$ be a vector space over $\mathbb F$, let $I$ be a finite index set, and let $L_i:E\to\mathbb F$ for $i\in I$ and $K:E\to\mathbb F$ be linear forms. If $K$ vanishes on $\bigcap_{i\in I}\ker L_i$, then $K$ lies in the span of the $L_i$: there are $c_i\in\mathbb F$ with

$$
K=\sum_{i\in I}c_i\,L_i .
$$

## Sources

- [Mathlib, `mem_span_of_iInf_ker_le_ker`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dual/Lemmas.lean#L400 "mem_span_of_iInf_ker_le_ker").
