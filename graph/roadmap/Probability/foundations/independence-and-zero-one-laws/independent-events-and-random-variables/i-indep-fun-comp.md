# Measurable functions of independent random variables are independent

Let $\mu$ be a measure on a measurable space $\Omega$ and $\iota$ an index set, and for each $i \in \iota$ let $f_i \colon \Omega \to \beta_i$ be a map into a measurable space $\beta_i$ and $g_i \colon \beta_i \to \gamma_i$ a measurable map into a measurable space $\gamma_i$. If the family $(f_i)_{i \in \iota}$ is independent with respect to $\mu$, then so is the family $(g_i \circ f_i)_{i \in \iota}$. Here a family $(f_i)$ is independent with respect to $\mu$ when the σ-algebras $\{f_i^{-1}(B) : B \subseteq \beta_i \text{ measurable}\}$ are: $\mu\big(\bigcap_{i \in s} A_i\big) = \prod_{i \in s} \mu(A_i)$ for every finite set $s \subseteq \iota$ and every choice of sets $A_i$ in the σ-algebra of $f_i$, $i \in s$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`ProbabilityTheory.iIndepFun.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Basic.lean#L668 "ProbabilityTheory.iIndepFun.comp").
