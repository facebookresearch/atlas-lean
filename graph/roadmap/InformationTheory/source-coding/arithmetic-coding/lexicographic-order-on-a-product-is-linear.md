# The lexicographic order on a product over a well-founded linear order is linear

Let $\iota$ be a linearly ordered set whose strict order $<$ is well founded, and for each $i \in \iota$ let $\beta_i$ be a linearly ordered set. On the product $\prod_{i \in \iota} \beta_i$, write $x < y$ when there is an $i \in \iota$ with $x_j = y_j$ for every $j < i$ and $x_i < y_i$. This lexicographic relation is the strict order of a linear order on $\prod_{i \in \iota} \beta_i$ in which $x \le y$ means that $x < y$ or $x = y$: it is irreflexive and transitive, and any two distinct elements $x$ and $y$ satisfy $x < y$ or $y < x$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577, `Pi.Lex.linearOrder`, <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577/Mathlib/Order/PiLex.lean#L135-L139>.
