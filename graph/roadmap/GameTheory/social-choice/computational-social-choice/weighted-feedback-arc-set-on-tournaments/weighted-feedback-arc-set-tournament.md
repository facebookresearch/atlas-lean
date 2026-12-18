# Weighted feedback arc set on tournaments

Fix $b \in (0, 1]$. An instance of *weighted feedback arc set on tournaments* is a finite set $V$ of $n$ vertices with nonnegative weights $w_{xy}$ for all ordered pairs of distinct $x, y \in V$, such that $b \le w_{xy} + w_{yx} \le 1$ for every pair. A solution is a strict total order $<$ on $V$, and its *cost* is

$$\sum_{\{x, y\} \subseteq V,\ y < x} w_{xy},$$

the total weight of the ordered pairs $(x, y)$ that the order places the other way round. The problem asks for a total order of minimum cost. The *unweighted* problem on a tournament (a complete directed graph with exactly one arc between any two vertices) is the case $w_{xy} = 1$ if $x \to y$ is an arc and $w_{xy} = 0$ otherwise. In *Kemeny–Young rank aggregation*, given rankings $\pi_1, \dots, \pi_m$ of $V$, the weight $w_{xy}$ is the fraction of the $\pi_j$ that rank $x$ before $y$, so that $b = 1$ and the cost of an order is its average number of pairwise disagreements with the input rankings.

## Depends on

- [Kemeny Score](../../voting-rules-and-majority-relations/voting-rules/kemeny-score.md)
- [Kendall Tau](../../voting-rules-and-majority-relations/voting-rules/kendall-tau.md)

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- C. Kenyon-Mathieu and W. Schudy, "How to Rank with Few Errors: A PTAS for Weighted Feedback Arc Set on Tournaments", in *Proceedings of the 39th Annual ACM Symposium on Theory of Computing* (STOC 2007), ACM, 2007, <https://doi.org/10.1145/1250790.1250806>; camera-ready copy, on C. Mathieu's Brown page: <http://static.cs.brown.edu/people/claire/stoc07.pdf>. Problem 1 (Weighted FAS Tournament) and the description of Kemeny–Young rank aggregation in Section 1.
