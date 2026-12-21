# Two members of an independent family of random variables are independent

Let $\mu$ be a measure on a measurable space $\Omega$ and $\iota$ an index set, and for each $i \in \iota$ let $f_i \colon \Omega \to \beta_i$ be a map into a measurable space $\beta_i$. If the family $(f_i)_{i \in \iota}$ is independent with respect to $\mu$, then for all indices $i \ne j$ the maps $f_i$ and $f_j$ are independent with respect to $\mu$: $\mu(A \cap B) = \mu(A)\,\mu(B)$ for every set $A$ in the σ-algebra $\{f_i^{-1}(C) : C \subseteq \beta_i \text{ measurable}\}$ of $f_i$ and every set $B$ in that of $f_j$. Here the family is independent with respect to $\mu$ when $\mu\big(\bigcap_{k \in s} A_k\big) = \prod_{k \in s} \mu(A_k)$ for every finite set $s \subseteq \iota$ and every choice of sets $A_k$ in the σ-algebra of $f_k$, $k \in s$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`ProbabilityTheory.iIndepFun.indepFun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Basic.lean#L448 "ProbabilityTheory.iIndepFun.indepFun").
