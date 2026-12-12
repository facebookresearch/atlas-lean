# Manurangsi: almost-polynomial ETH-hardness of densest k-subgraph

Manurangsi proved that, under the Exponential Time Hypothesis, densest k-subgraph cannot be approximated within an almost polynomial factor.

**Theorem (Manurangsi, 2017).** Assume the Exponential Time Hypothesis. Then there is a constant $c > 0$ such that no polynomial-time algorithm approximates densest $k$-subgraph on $n$-vertex graphs within a factor $n^{1/(\log\log n)^{c}}$; that is, given $G$ and $k$, no such algorithm outputs a $k$-vertex subgraph whose number of edges is within that factor of the maximum.

## Expansion

Starting from 3SAT on $N$ variables and $O(N)$ clauses, the reduction builds a graph whose vertices are partial assignments to subsets of variables of size about $N/\mathrm{polylog}$, with edges between consistent pairs. In the YES case a satisfying assignment gives a dense clique; in the NO case Manurangsi proves via a birthday-repetition style argument and a counting bound on almost-consistent families that every $k$-subgraph is sparse. The parameters are tuned so that the graph has $2^{N/\mathrm{polylog} N}$ vertices, which ETH makes infeasible to beat.

Key unstated prerequisites needed before this node is ready for formalization:

- Exponential Time Hypothesis and its use with sparsification for 3SAT with $O(N)$ clauses.
- Birthday-repetition constructions of label-cover-like graphs from partial assignments.

## Depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../../fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Proof depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../../fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Sources

- P. Manurangsi, "Almost-polynomial ratio ETH-hardness of approximating densest k-subgraph", Proceedings of the 49th Annual ACM Symposium on Theory of Computing (STOC 2017), 954–961, [doi:10.1145/3055399.3055412](https://doi.org/10.1145/3055399.3055412) (main theorem, stated in the abstract and Section 1).
