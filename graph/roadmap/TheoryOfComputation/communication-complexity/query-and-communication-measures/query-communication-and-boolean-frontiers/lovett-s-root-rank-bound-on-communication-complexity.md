# Lovett's $O(\sqrt{r} \log r)$ upper bound on communication complexity from rank

Every Boolean function $f : X \times Y \to \{0,1\}$ whose real communication matrix has rank $r = \operatorname{rank}_{\mathbb{R}}(M_f) \ge 2$ satisfies deterministic communication complexity $D(f) = O(\sqrt{r} \log r)$.

## Statement

There exists an absolute constant $C > 0$ such that for all finite nonempty sets $X, Y$ and every function $f : X \times Y \to \{-1, 1\}$ whose $\pm 1$ matrix has rank $r \ge 2$ over $\mathbb{R}$, there is a deterministic protocol computing $f$ of cost at most $C \sqrt{r} \log_2 r$. For the $\{0,1\}$-valued $f$ of the statement above, the $0/1$ matrix $M_f$ and the $\pm 1$ matrix $J - 2M_f$, with $J$ the all-ones matrix, have ranks differing by at most $1$, so $D(f) = O(\sqrt{r} \log r)$ in either form.

Together with the log-rank lower bound $D(f) \ge \lceil \log_2 r \rceil$, this bounds deterministic communication complexity between $\log_2 r$ and $O(\sqrt{r} \log r)$.

## Depends on

- [Log-rank lower bound](../../deterministic-communication-protocols/log-rank-le-comm-complexity.md)

## Proof depends on

- [Low-rank sign matrices have large discrepancy](low-rank-sign-matrices-have-large-discrepancy.md)
- [Large discrepancy gives large nearly monochromatic rectangles](large-discrepancy-gives-large-nearly-monochromatic-rectangles.md)
- [Nearly monochromatic rectangles of low-rank sign matrices contain monochromatic ones](nearly-monochromatic-rectangles-of-low-rank-sign-matrices-contain-monochromatic-ones.md)
- [Large monochromatic rectangles give protocols for low-rank functions](monochromatic-rectangles-give-protocols-for-low-rank-functions.md)

## Background

- [The log-rank conjecture (open)](../../deterministic-communication-protocols/log-rank-conjecture.md): The log-rank conjecture predicts a polylogarithmic upper bound $D(f) = O((\log r)^c)$.

## Sources

- S. Lovett, "Communication is bounded by root of rank", *Journal of the ACM* 63(1):1:1–1:9, 2016, [https://doi.org/10.1145/2724704](https://doi.org/10.1145/2724704); read in arXiv:1306.1877v2, whose numbering is used here: Theorem 1.1 and its proof in Section 4.
