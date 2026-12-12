# Ailon–Charikar–Newman: pivoting for feedback arc set in tournaments and rank aggregation

The randomized pivot algorithm orders the vertices of a tournament with an expected number of backward arcs at most three times the minimum feedback arc set, and its better-of-two combination with the best input ranking is an expected $11/7$-approximation for Kemeny rank aggregation; minimum feedback arc set in tournaments has no polynomial-time algorithm unless NP ⊆ BPP.

**Theorem (Ailon, Charikar and Newman, 2008).** A *tournament* $T$ on a finite set $V$ with $n = |V| \ge 1$ has, for every pair of distinct $u, v \in V$, exactly one of the arcs $u \to v$, $v \to u$. For a linear order $\sigma$ of $V$, an arc $u \to v$ is *backward* if $v$ precedes $u$ in $\sigma$; the *feedback arc set in tournaments* problem (FAS-Tour) asks for an order with the minimum number $\mathrm{OPT}(T)$ of backward arcs. The *pivot algorithm* on $T$ picks a pivot $v$ uniformly at random, places every $u$ with $u \to v$ before $v$ and every $u$ with $v \to u$ after $v$, and recurses independently on the two sides (a side with at most one vertex is returned as is).

1. For every tournament $T$, the expected number of backward arcs of the order returned by the pivot algorithm is at most $3 \, \mathrm{OPT}(T)$.
2. (Kemeny rank aggregation.) Let $\pi_1, \dots, \pi_k$ be $k \ge 1$ linear orders of $V$ with $k$ odd, and let $d$ be the Kendall tau distance, the number of pairs ordered oppositely by two linear orders. Since $k$ is odd, every pair $u, v$ is ordered $u$ before $v$ by a strict majority of the $\pi_i$ or by a strict minority, so the *majority tournament*, with $u \to v$ when a strict majority places $u$ before $v$, is a tournament. Let $\sigma_1$ be the output of the pivot algorithm on the majority tournament and $\sigma_2$ an input ranking $\pi_j$ minimizing $\sum_i d(\pi_j, \pi_i)$. Then the better of $\sigma_1, \sigma_2$ has expected total distance $\mathbb E\big[\min_{\sigma \in \{\sigma_1, \sigma_2\}} \sum_i d(\sigma, \pi_i)\big] \le \tfrac{11}{7} \min_\sigma \sum_i d(\sigma, \pi_i)$, the minimum running over all linear orders $\sigma$ of $V$.
3. (Hardness.) Unless $\mathrm{NP} \subseteq \mathrm{BPP}$, there is no polynomial-time algorithm for minimum feedback arc set in tournaments; the source proves this by a randomized polynomial-time reduction from feedback arc set in general digraphs.

The guarantees of parts 1 and 2 are in expectation over the algorithm's random pivots. Part 2 is stated for odd $k$, where the majority relation has no ties; the source treats rank aggregation through a weighted version of FAS-Tour.

## Expansion

An arc becomes backward in the pivot algorithm only when the pivot, chosen among the vertices still in the same subproblem, forms a directed triangle with the arc's endpoints. Each directed triangle is charged at most once, and the expected charges, viewed as a fractional packing of directed triangles, are dominated by the optimum because every feedback arc set must contain an arc of every directed triangle; this LP-duality argument gives the factor $3$. For rank aggregation, the pairwise weights $w_{uv}$, the fraction of input rankings placing $u$ before $v$, satisfy $w_{uv} + w_{vu} = 1$ and triangle inequalities, and the Kemeny objective is a weighted feedback arc set problem in these weights; analysing pivoting on the majority tournament against these constraints and combining with the guarantee of the best input ranking (at most twice the optimum, by the triangle inequality for $d$) yields $11/7$. The hardness result is a randomized polynomial-time reduction from minimum feedback arc set in general digraphs, which is NP-hard, to the tournament case.

Key unstated prerequisites needed before this node is ready for formalization:

- Tournaments, linear orders, backward arcs, and the Kendall tau distance with the Kemeny objective as weighted feedback arc set.
- The triangle-charging LP-duality analysis of the pivot algorithm, and its extension to weights satisfying $w_{uv} + w_{vu} = 1$ and the triangle inequalities.
- The bound of $2$ for the best input ranking.
- Randomized polynomial-time reductions, the class BPP, and NP-hardness of feedback arc set in digraphs.

## Depends on

- [Weighted feedback arc set on tournaments](weighted-feedback-arc-set-on-tournaments/weighted-feedback-arc-set-tournament.md)

## Proof depends on

- [Weighted feedback arc set on tournaments](weighted-feedback-arc-set-on-tournaments/weighted-feedback-arc-set-tournament.md)

## Sources

- Nir Ailon, Moses Charikar and Alantha Newman, "Aggregating inconsistent information: ranking and clustering", Journal of the ACM 55(5) (2008), Article 23, 1–27, [https://doi.org/10.1145/1411509.1411513](https://doi.org/10.1145/1411509.1411513) (main results; the hardness statement is in the abstract).
