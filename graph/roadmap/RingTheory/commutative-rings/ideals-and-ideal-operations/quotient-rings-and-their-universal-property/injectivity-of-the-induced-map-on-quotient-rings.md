# Injectivity of the induced map on quotient rings

Let $R$ and $S$ be rings with identity, not necessarily commutative. Let $f:R\to S$ be a unital ring homomorphism, and let $J$ and $I$ be two-sided ideals of $R$ and $S$, respectively. Write $f^{-1}(I)=\{r\in R:f(r)\in I\}$.

Assume $J\subseteq f^{-1}(I)$, so the induced ring homomorphism is defined by

$$
\bar f:R/J\longrightarrow S/I,\qquad r+J\longmapsto f(r)+I.
$$

If $f^{-1}(I)\subseteq J$, then $\bar f$ is injective. Neither ideal is required to be proper.

## Sources

- [Mathlib, `Ideal.quotientMap_injective'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L668-L674).
