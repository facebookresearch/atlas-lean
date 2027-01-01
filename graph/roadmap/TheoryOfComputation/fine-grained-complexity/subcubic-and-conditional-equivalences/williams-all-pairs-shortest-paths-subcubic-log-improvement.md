# Williams's $n^3 / 2^{\Omega(\sqrt{\log n})}$ algorithm for All-Pairs Shortest Paths

All-Pairs Shortest Paths on $n$-vertex real-weighted graphs without negative cycles is solvable in randomized time $n^3 / 2^{\Omega(\sqrt{\log n})}$ via the polynomial method from circuit complexity, beating every $n^3 / \mathrm{polylog}(n)$ bound without refuting the APSP Hypothesis.

## Statement

There exists an absolute constant $c > 0$ such that All-Pairs Shortest Paths on $n$-vertex graphs with real edge weights and no negative cycles (and Min-Plus Matrix Multiplication of real $n \times n$ matrices) is solvable, on a real RAM with exact addition and comparison, in randomized (and, by Chan–Williams, deterministic) time

$$
\frac{n^3}{2^{c \sqrt{\log_2 n}}}.
$$

This achieves a super-polylogarithmic improvement over $O(n^3)$ while remaining $n^{3 - o(1)}$, consistent with the APSP Hypothesis.

## Expansion

Factor Ryan Williams's polynomial-method algorithm into four modular components:

1. *Reduction to $n \times d$ by $d \times n$ rectangular Min-Plus Product*: choose block width $d = 2^{\Theta(\sqrt{\log n})}$ and use $\lceil n/d \rceil$ rectangular products for the $n \times n$ Min-Plus Product, duplicating a valid shared index to fill the final block.
2. *Fredman's trick to small-degree Boolean comparison*: reduce computing the argmin over $k \in [d]$ to evaluating an $\mathrm{AC}^0[2]$ circuit of depth $3$ on pairwise difference sign bits.
3. *Razborov–Smolensky probabilistic polynomial approximation*: approximate the depth-$3$ comparison circuit over $\mathbb{F}_2$ by a random polynomial of degree $O(\log^2 d)$ with error at most $1 / (10 d)$.
4. *Fast rectangular matrix multiplication over $\mathbb{F}_2$*: evaluate the probabilistic polynomial simultaneously on all $n^2$ output pairs via Coppersmith's $O(n^{2 + o(1)})$ rectangular matrix multiplication for inner dimension $n^{0.1}$, saving a factor of $d = 2^{\Omega(\sqrt{\log n})}$.

Blocking reduces the square min-plus product to rectangular min-plus products. At the other end of the algorithm, Coppersmith's bound gives the cost of ordinary rectangular products over $\mathbb{F}_2$ once the inner dimension is small enough. The steps connecting these two results remain to be expanded: Fredman's preprocessing for real weights, the comparison circuit, its probabilistic polynomial approximation, and the batching and error analysis. The Chan–Williams derandomization also remains to be expanded.

## Depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Subcubic equivalence of APSP, Min-Plus Product, and Negative Triangle](subcubic-equivalence-of-apsp-and-negative-triangle.md)

## Proof depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Subcubic equivalence of APSP, Min-Plus Product, and Negative Triangle](subcubic-equivalence-of-apsp-and-negative-triangle.md)
- [Blocking a square min-plus product into rectangular products](blocking-square-min-plus-products.md)
- [Fast rectangular matrix multiplication over $\mathbb{F}_2$ at inner dimension $n^{1/10}$](rectangular-matrix-multiplication-over-f2.md)

## Sources

- R. Williams, "Faster all-pairs shortest paths via circuit complexity", *SIAM Journal on Computing* 47(5):1965–1985, 2018 (STOC 2014), Theorem 1.1, [https://doi.org/10.1137/15M1024524](https://doi.org/10.1137/15M1024524).
- T. M. Chan and R. Williams, "Deterministic APSP, orthogonal vectors, and more: quickly derandomizing Razborov–Smolensky", *ACM Transactions on Algorithms* 17(1):2:1–2:14, 2021, [https://doi.org/10.1145/3402926](https://doi.org/10.1145/3402926).
