# The splitting sign takes the values $1$, $-1$, $0$

For every number field $K$ and every
natural number $p$, `NumberField.quadraticSplittingSign K p` is $1$, $-1$ or $0$.

This holds by the definition; the hypotheses $[K : \mathbb{Q}] = 2$ and "$p$ prime" are not needed
and are dropped. That the three values are the splitting types (split, inert, ramified) is
`NumberField.quadraticSplittingSign_eq_one_iff`, `NumberField.quadraticSplittingSign_eq_neg_one_iff`
and `NumberField.quadraticSplittingSign_eq_zero_iff`.
