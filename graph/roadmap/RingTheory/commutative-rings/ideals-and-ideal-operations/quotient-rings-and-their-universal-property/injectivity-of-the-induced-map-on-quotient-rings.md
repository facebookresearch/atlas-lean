# Injectivity of the induced map on quotient rings

Let $R$ and $S$ be rings with identity, not necessarily commutative. Let $f:R\to S$ be a unital ring homomorphism, and let $J$ and $I$ be two-sided ideals of $R$ and $S$, respectively. Write $f^{-1}(I)=\{r\in R:f(r)\in I\}$.

Assume $J\subseteq f^{-1}(I)$, so the induced ring homomorphism is defined by

$$
\bar f:R/J\longrightarrow S/I,\qquad r+J\longmapsto f(r)+I.
$$

If $f^{-1}(I)\subseteq J$, then $\bar f$ is injective. Neither ideal is required to be proper.

## Sources

- [Mathlib, `Ideal.quotientMap_injective'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L668-L674).
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, item 2.12, last paragraph, p. 7, for commutative rings and $J=f^{-1}(I)$.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, (1.6) (Residue rings), pp. 3–4, for the induced map on residue classes.
