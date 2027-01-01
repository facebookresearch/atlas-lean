# Large monochromatic rectangles give protocols for low-rank functions

If every $\pm 1$ function of rank $r$ has a monochromatic rectangle of density $2^{-c(r)}$, then every function of rank $r$ has a deterministic protocol of depth $O(\log^2 r + \sum_i c(r/2^i))$.

Let $X$ and $Y$ be finite nonempty sets and $f : X \times Y \to \{-1, 1\}$. A *rectangle* is a set $A \times B$ with $A \subseteq X$ and $B \subseteq Y$. The *rank* of $f$ is the rank over $\mathbb{R}$ of its $X \times Y$ matrix of values $\pm 1$. A rectangle is *monochromatic* if $f$ is constant on it. Deterministic protocols and their depth are as on the [deterministic communication complexity](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-complexity.md) page, with leaves labelled by $\pm 1$.

**Theorem (Nisan and Wigderson; nondecreasing-$c$ form via Lovett's proof sketch).** Let $c : (0, \infty) \to [0, \infty)$ be nondecreasing, and assume that for every $r \ge 1$, every $f : X \times Y \to \{-1, 1\}$ of rank $r$, over all finite nonempty $X$ and $Y$, has a monochromatic rectangle $R$ with $|R| \ge 2^{-c(r)} |X \times Y|$. Then every $f : X \times Y \to \{-1, 1\}$ of rank $r$ is computed by a deterministic protocol of depth at most

$$
C\Big(\log_2^2 r + \sum_{i=0}^{\lfloor \log_2 r \rfloor} c(r / 2^i)\Big),
$$

where $C$ is an absolute constant.

## Depends on

- [Deterministic communication complexity](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-complexity.md)

## Proof depends on

- [Logarithmic-depth protocol rebalancing](../../rectangles-rank-and-deterministic-protocols/balanced-protocol.md)

## Proof sketch

Lovett's proof sketch (Section 4.1) splits the matrix along a monochromatic rectangle, lets the player whose side has rank at most $r/2 + 1$ send one bit, and counts the leaves of the resulting protocol tree in phases in which the rank halves; a protocol tree with $L$ leaves is then balanced to depth $O(\log L)$ (E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Chapter 2, Lemma 2.8, cited by the source).

## Sources

- S. Lovett, "Communication is bounded by root of rank", *Journal of the ACM* 63(1):1:1–1:9, 2016, [https://doi.org/10.1145/2724704](https://doi.org/10.1145/2724704); read in arXiv:1306.1877v2, whose numbering is used here: Theorem 1.4 and its proof sketch in Section 4.1. The printed Theorem 1.4 has no monotonicity condition on $c$; this page states the form, for nondecreasing $c$, that the sketch of Section 4.1 supports.
- N. Nisan and A. Wigderson, "On Rank vs. Communication Complexity", *Combinatorica* 15(4):557–565, 1995 (cited by the source, whose proof covers only the case related to the log-rank conjecture; not read here).
