# Low-rank sign matrices have large discrepancy

For a $\pm 1$ function $f$ of rank $r$ and every distribution $\mu$, some rectangle $R$ has $\big|\sum_{(x, y) \in R} \mu(x, y) f(x, y)\big| \ge 1/(8\sqrt r)$.

Let $X$ and $Y$ be finite nonempty sets and $f : X \times Y \to \{-1, 1\}$. The *rank* of $f$ is the rank over $\mathbb{R}$ of its $X \times Y$ matrix of values $\pm 1$, and $\mathrm{disc}(f)$ is its [discrepancy](discrepancy-of-a-sign-function.md).

**Theorem (Linial, Mendelson, Schechtman and Shraibman; Linial and Shraibman).** If $f$ has rank $r$, then $\mathrm{disc}(f) \ge 1 / (8\sqrt r)$.

## Depends on

- [Discrepancy of a sign function](discrepancy-of-a-sign-function.md)

## Expansion

Lovett states this bound as Theorem 2.1, citing Linial, Mendelson, Schechtman and Shraibman and Linial and Shraibman (both under Sources) without proof. A good expansion reads those sources and links pages for the results their proof uses.

## Sources

- S. Lovett, "Communication is bounded by root of rank", *Journal of the ACM* 63(1):1:1–1:9, 2016, [https://doi.org/10.1145/2724704](https://doi.org/10.1145/2724704); read in arXiv:1306.1877v2, whose numbering is used here: Section 1.1 and Section 2 (the definitions of rank and discrepancy, and Theorem 2.1).
- N. Linial, S. Mendelson, G. Schechtman and A. Shraibman, "Complexity measures of sign matrices", *Combinatorica* 27(4):439–463, 2007 (cited by the source; not read here).
- N. Linial and A. Shraibman, "Learning complexity vs communication complexity", *Combinatorics, Probability and Computing* 18(1–2):227–245, 2009 (cited by the source; not read here).
