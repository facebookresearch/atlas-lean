# Lovett's $O(\sqrt{r} \log r)$ upper bound on communication complexity from rank

Every Boolean function $f : X \times Y \to \{0,1\}$ whose real communication matrix has rank $r = \operatorname{rank}_{\mathbb{R}}(M_f) \ge 2$ satisfies deterministic communication complexity $D(f) = O(\sqrt{r} \log r)$.

## Statement

There exists an absolute constant $C > 0$ such that for all finite nonempty sets $X, Y$ and every Boolean function $f : X \times Y \to \{0,1\}$ with $r = \operatorname{rank}_{\mathbb{R}}(M_f) \ge 2$,

$$
D(f) \le C \sqrt{r} \log_2 r.
$$

Together with the log-rank lower bound $D(f) \ge \lceil \log_2 r \rceil$, this bounds deterministic communication complexity between $\log_2 r$ and $O(\sqrt{r} \log r)$.

## Expansion

Decompose Lovett's proof into four modular lemmas:

1. *Nearly monochromatic rectangle via discrepancy* (Lemma 1.2): factor $M_f$ in $\mathbb{R}^r$ with bounded row/column norms and use Lovett's discrepancy-based hyperplane-rounding argument to find a rectangle $R$ of density at least $2^{-O(\sqrt{r} \log r)}$ with $|\mathbb{E}[f \mid R]| \ge 1 - 1 / (2r)$.
2. *Gavinsky–Lovett monochromatic sub-rectangle* (Claim 1.3): extract from $R$ a strictly monochromatic sub-rectangle $R' \subseteq R$ of size $|R'| \ge |R| / 8$, proving every rank-$r$ Boolean matrix contains a monochromatic rectangle of density at least $2^{-c(r)}$ with $c(r) = O(\sqrt{r} \log r)$.
3. *Nisan–Wigderson rank-halving recursion* (Theorem 1.4): prove that a monochromatic-rectangle density bound $2^{-c(r)}$ yields a deterministic protocol of depth $O(\log^2 r + \sum_{i=0}^{\log_2 r} c(r / 2^i))$.
4. *Geometric summation*: evaluate $\sum_{i=0}^{\log_2 r} \sqrt{r/2^i} \log(r/2^i) = O(\sqrt{r} \log r)$.

## Depends on

- [Log-rank lower bound](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/log-rank-le-comm-complexity.md)

## Proof depends on

- [Log-rank lower bound](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/log-rank-le-comm-complexity.md)

## Background

- [The log-rank conjecture (open)](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/log-rank-conjecture.md): The log-rank conjecture predicts a polylogarithmic upper bound $D(f) = O((\log r)^c)$.

## Sources

- S. Lovett, "Communication is bounded by root of rank", *Journal of the ACM* 63(1):1:1–1:9, 2016, Theorem 1.1, [https://doi.org/10.1145/2724704](https://doi.org/10.1145/2724704).
