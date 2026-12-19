# Low-rank sign matrices have large discrepancy

For a $\pm 1$ function $f$ of rank $r$ and every distribution $\mu$, some rectangle $R$ has $\big|\sum_{(x, y) \in R} \mu(x, y) f(x, y)\big| \ge 1/(8\sqrt r)$.

Let $X$ and $Y$ be finite nonempty sets and $f : X \times Y \to \{-1, 1\}$. The *rank* of $f$ is the rank over $\mathbb{R}$ of its $X \times Y$ matrix of values $\pm 1$, and $\mathrm{disc}(f)$ is its [discrepancy](discrepancy-of-a-sign-function.md).

**Theorem (Linial, Mendelson, Schechtman and Shraibman; Linial and Shraibman).** If $f$ has rank $r$, then $\mathrm{disc}(f) \ge 1 / (8\sqrt r)$.

## Depends on

- [Discrepancy of a sign function](discrepancy-of-a-sign-function.md)

## Expansion

Lovett states this bound as Theorem 2.1, citing Linial, Mendelson, Schechtman and Shraibman and Linial and Shraibman (both under Sources) without proof. A good expansion links pages for the results of those sources listed under Sources.

## Sources

- S. Lovett, "Communication is bounded by root of rank", *Journal of the ACM* 63(1):1:1–1:9, 2016, [https://doi.org/10.1145/2724704](https://doi.org/10.1145/2724704); read in arXiv:1306.1877v2, whose numbering is used here: Section 1.1 and Section 2 (the definitions of rank and discrepancy, and Theorem 2.1).
- N. Linial, S. Mendelson, G. Schechtman and A. Shraibman, "Complexity measures of sign matrices", *Combinatorica* 27(4):439–463, 2007, [doi:10.1007/s00493-007-2160-5](https://doi.org/10.1007/s00493-007-2160-5): Corollary 3.2, p. 447 ("mc(A) ≤ γ₂(A)"), and Lemma 4.2, p. 451 ("In particular, if A is a sign matrix then γ₂²(A) ≤ rank(A)").
- N. Linial and A. Shraibman, "Learning complexity vs. communication complexity", in *Proceedings of the 23rd Annual IEEE Conference on Computational Complexity (CCC 2008)*, pp. 53–63, [doi:10.1109/CCC.2008.28](https://doi.org/10.1109/CCC.2008.28): the definition of discrepancy and Theorem 5, p. 55 ("For every sign matrix A, (1/8) m(A) ≤ disc(A) ≤ 8m(A)", where mc(A) = m(A)⁻¹), proved as Theorem 13, p. 57.
