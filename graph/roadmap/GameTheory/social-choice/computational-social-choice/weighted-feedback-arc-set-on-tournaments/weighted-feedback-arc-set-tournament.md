# Weighted feedback arc set on tournaments

Fix a real number $b$; the source takes $b \in (0, 1]$. An instance of *weighted feedback arc set on tournaments* on a finite set $V$ of vertices, possibly empty, is a family of real weights $w_{xy}$, one for each ordered pair of vertices, such that $w_{xy} \ge 0$ and $b \le w_{xy} + w_{yx} \le 1$ for all distinct $x, y \in V$ (the weights $w_{xx}$ play no role). A solution is a strict total order $<$ on $V$, and its *cost* is

$$\sum_{\substack{x,y\in V\\y<x}} w_{xy},$$

the total weight of the ordered pairs $(x, y)$ that the order places the other way round. An order is *optimal* if its cost is at most the cost of every strict total order on $V$; the problem asks for an optimal order. The *unweighted* problem on a tournament (a complete directed graph with exactly one arc between any two distinct vertices) is the instance with $b = 1$, $w_{xy} = 1$ if $x \to y$ is an arc and $w_{xy} = 0$ otherwise. In *Kemeny–Young rank aggregation*, given $m \ge 1$ rankings $\pi_1, \dots, \pi_m$ of $V$, the weight $w_{xy}$ is the fraction of the $\pi_j$ that rank $x$ before $y$, so that $b = 1$.

## Sources

- C. Kenyon-Mathieu and W. Schudy, "How to Rank with Few Errors: A PTAS for Weighted Feedback Arc Set on Tournaments", in *Proceedings of the 39th Annual ACM Symposium on Theory of Computing* (STOC 2007), ACM, 2007, <https://doi.org/10.1145/1250790.1250806>; camera-ready copy, on C. Mathieu's Brown page: <http://static.cs.brown.edu/people/claire/stoc07.pdf>. Problem 1 (Weighted FAS Tournament) and the description of Kemeny–Young rank aggregation in Section 1.

The source describes rank aggregation in words; the explicit weights above instantiate the same weighted problem.
