# Low-rank sign matrices have large discrepancy

Under every distribution some rectangle has bias at least $1/(8\sqrt r)$ for a $\pm 1$ function of rank $r$.

Let $X$ and $Y$ be finite nonempty sets and $f : X \times Y \to \{-1, 1\}$. A *rectangle* is a set $A \times B$ with $A \subseteq X$ and $B \subseteq Y$. The *rank* of $f$ is the rank over $\mathbb{R}$ of its $X \times Y$ matrix of values $\pm 1$. For a probability distribution $\mu$ on $X \times Y$, the *discrepancy* of $f$ with respect to $\mu$ is

$$
\mathrm{disc}_\mu(f) = \max_{R} \Big| \sum_{(x, y) \in R} \mu(x, y)\, f(x, y) \Big| ,
$$

the maximum over rectangles $R$, and the *discrepancy* of $f$ is $\mathrm{disc}(f) = \min_\mu \mathrm{disc}_\mu(f)$.

**Theorem (Linial, Mendelson, Schechtman and Shraibman; Linial and Shraibman).** If $f$ has rank $r$, then $\mathrm{disc}(f) \ge 1 / (8\sqrt r)$.

## Expansion

Lovett states this bound as Theorem 2.1, citing Linial, Mendelson, Schechtman and Shraibman ("Complexity Measures of Sign Matrices") and Linial and Shraibman ("Learning Complexity vs. Communication Complexity") without proof. A good expansion reads those sources and links pages for the results their proof uses.

## Sources

- S. Lovett, "Communication is bounded by root of rank", *Journal of the ACM* 63(1):1:1–1:9, 2016, [https://doi.org/10.1145/2724704](https://doi.org/10.1145/2724704); read in arXiv:1306.1877v2, whose numbering is used here: Section 1.1 and Section 2 (the definitions of rank and discrepancy, and Theorem 2.1).
