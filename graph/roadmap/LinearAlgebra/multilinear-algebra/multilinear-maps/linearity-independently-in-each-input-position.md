# Linearity independently in each input position

Let $\sigma:R\to S$ be a homomorphism of semirings, let $(M_i)_{i\in I}$ be a family of $R$-modules, and let $N$ be an $S$-module. A multilinear map over $\sigma$ is a function from the tuples $\prod_{i\in I}M_i$ to $N$ that is additive in each input separately. Multiplying one input by $r\in R$, with the others held fixed, multiplies the output by $\sigma(r)$.

Source: Mathlib, [`MultilinearMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Multilinear/Basic.lean#L91 "MultilinearMap").
