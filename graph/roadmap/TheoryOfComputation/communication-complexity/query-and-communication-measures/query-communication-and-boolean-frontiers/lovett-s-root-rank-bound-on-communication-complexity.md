# Lovett's $O(\sqrt{r} \log r)$ upper bound on communication complexity from rank

Every function $f : X \times Y \to \{-1, 1\}$ whose $\pm 1$ matrix has rank $r \ge 2$ over $\mathbb{R}$ is computed by a deterministic protocol of depth $O(\sqrt{r} \log r)$.

## Statement

There exists an absolute constant $C > 0$ such that for all finite nonempty sets $X, Y$ and every function $f : X \times Y \to \{-1, 1\}$ whose $\pm 1$ matrix has rank $r \ge 2$ over $\mathbb{R}$, there is a deterministic protocol computing $f$ of depth at most $C \sqrt{r} \log_2 r$. Deterministic protocols and their depth are as on the [deterministic communication complexity](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-complexity.md) page, with leaves labelled by $\pm 1$.

## Depends on

- [Deterministic communication complexity](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-complexity.md)

## Proof depends on

- [Low-rank sign matrices have large discrepancy](low-rank-sign-matrices-have-large-discrepancy.md)
- [Large discrepancy gives large nearly monochromatic rectangles](large-discrepancy-gives-large-nearly-monochromatic-rectangles.md)
- [Nearly monochromatic rectangles of low-rank sign matrices contain monochromatic ones](nearly-monochromatic-rectangles-of-low-rank-sign-matrices-contain-monochromatic-ones.md)
- [Large monochromatic rectangles give protocols for low-rank functions](monochromatic-rectangles-give-protocols-for-low-rank-functions.md)

## Background

- [Log-rank lower bound](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/log-rank-le-comm-complexity.md): deterministic communication complexity is bounded from below by the logarithm of the rank of the $0/1$ communication matrix.
- [The log-rank conjecture (open)](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/log-rank-conjecture.md): The log-rank conjecture predicts a polylogarithmic upper bound $D(f) = O((\log r)^c)$.

## Sources

- S. Lovett, "Communication is bounded by root of rank", *Journal of the ACM* 63(1):1:1–1:9, 2016, [https://doi.org/10.1145/2724704](https://doi.org/10.1145/2724704); read in arXiv:1306.1877v2, whose numbering is used here: Theorem 1.1 and its proof in Section 4.
