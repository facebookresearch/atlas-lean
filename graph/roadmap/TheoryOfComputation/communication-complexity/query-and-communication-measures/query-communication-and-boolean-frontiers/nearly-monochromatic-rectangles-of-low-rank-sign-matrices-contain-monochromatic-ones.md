# Nearly monochromatic rectangles of low-rank sign matrices contain monochromatic ones

In a $\pm 1$ function of rank $r$, a rectangle on which the average is at least $1 - 1/(2r)$ contains a monochromatic rectangle of at least an eighth of its size.

Let $X$ and $Y$ be finite nonempty sets and $f : X \times Y \to \{-1, 1\}$. A *rectangle* is a set $A \times B$ with $A \subseteq X$ and $B \subseteq Y$. The *rank* of $f$ is the rank over $\mathbb{R}$ of its $X \times Y$ matrix of values $\pm 1$. A rectangle $R$ is *monochromatic* if $f$ is constant on $R$, and $\mathbb{E}[f \mid R]$ is the average of $f$ over $R$.

**Theorem (Gavinsky and Lovett).** Let $f : X \times Y \to \{-1, 1\}$ have rank $r \ge 1$, and let $R$ be a nonempty rectangle with $\mathbb{E}[f \mid R] \ge 1 - 1/(2r)$. Then there is a rectangle $R' \subseteq R$ with $|R'| \ge |R|/8$ on which $f$ is monochromatic.

## Background

- [Removing sparse errors in a communication matrix](../../rectangles-rank-and-deterministic-protocols/purify-low-rank-rectangle.md): a variant of the core of Claim 4.1 for $0/1$ matrices, with the hypothesis on the real rank of the $0/1$ indicator rather than of the $\pm 1$ matrix and a block of half the rows and half the columns.

## Sources

- S. Lovett, "Communication is bounded by root of rank", *Journal of the ACM* 63(1):1:1–1:9, 2016, [https://doi.org/10.1145/2724704](https://doi.org/10.1145/2724704); read in arXiv:1306.1877v2, whose numbering is used here: Claim 1.3 and Claim 4.1 with its proof (after Gavinsky and Lovett).
- D. Gavinsky and S. Lovett, "En Route to the log-rank Conjecture: New Reductions and Equivalent Formulations", *ICALP 2014*, Lecture Notes in Computer Science 8572, Springer, 2014, pp. 514–524 (cited by the source; not read here).
