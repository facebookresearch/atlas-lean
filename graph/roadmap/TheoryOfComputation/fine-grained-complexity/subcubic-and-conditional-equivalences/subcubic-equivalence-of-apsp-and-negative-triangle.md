# Subcubic equivalence of APSP, Min-Plus Product, and Negative Triangle

All-Pairs Shortest Paths, Min-Plus Matrix Multiplication, and Negative-Weight Triangle are subcubically equivalent: an $O(n^{3 - \varepsilon})$ algorithm for any one yields an $O(n^{3 - \delta})$ algorithm for all three.

## Statement

On $n$-vertex graphs (or $n \times n$ matrices) with integer weights in $\{-M, \dots, M\}$ where $M = \mathrm{poly}(n)$ in the word-RAM model with $O(\log n)$-bit words, the following three problems are fine-grained $(n^3, n^3)$-equivalent (subcubically equivalent):

1. All-Pairs Shortest Paths (APSP) on directed graphs with no negative cycles;
2. Min-Plus (Distance) Matrix Multiplication $(A \star B)_{i, j} = \min_k (A_{i, k} + B_{k, j})$;
3. Negative-Weight Triangle detection (deciding whether a weighted graph contains a triangle of total weight strictly less than $0$).

## Proof

Fischer–Meyer (1971) showed APSP $\equiv_{n^3, n^3}$ Min-Plus Product via recursive block decomposition and repeated squaring. Negative-Weight Triangle reduces directly to Min-Plus Product in $O(n^2)$ extra work by checking $\min_{i, j} ((W \star W)_{i, j} + W_{j, i}) < 0$ (see the reduction of Negative-Weight Triangle to Min-Plus Product). Conversely, Vassilevska Williams and Williams proved the subcubic reduction from Min-Plus Product to Negative-Weight Triangle by partitioning $A$ and $B$ into $n/s \times n/s$ blocks and using binary search with Negative-Weight Triangle calls to identify and remove witness triples $(i, k, j)$ achieving entries below a threshold, yielding truly subcubic Min-Plus Product from any truly subcubic Negative-Weight Triangle algorithm (the same paper further extends the equivalence class to Minimum-Weight Cycle, Second Shortest Simple Path, and Replacement Paths).

## Depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Proof depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)
- [A truly subcubic negative triangle detector gives a truly subcubic (min,+) product](../../../ComputerScience/graph-algorithms/shortest-paths/negative-triangle-reductions/subcubic-negative-triangle-gives-subcubic-min-plus.md)
- [Negative triangle detection with one (min,+) product](../../../ComputerScience/graph-algorithms/shortest-paths/negative-triangle-reductions/negative-triangle-via-min-plus.md)

## Sources

- V. Vassilevska Williams and R. Williams, "Subcubic equivalences between path, matrix, and triangle problems", *Journal of the ACM* 65(5):27:1–27:38, 2018, Theorem 1.1, [https://doi.org/10.1145/3186893](https://doi.org/10.1145/3186893).
