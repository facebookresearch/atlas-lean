# Chandra–Furst–Lipton: multiparty number-on-forehead protocols

Chandra, Furst and Lipton introduced the number-on-forehead model and showed that deciding whether three numbers sum to N requires unbounded communication, connecting multiparty protocols to Ramsey theory.

**Theorem (Chandra–Furst–Lipton, 1983).** In the three-player number-on-forehead model, player $i \in \{1,2,3\}$ sees the inputs $a_j$ for $j \ne i$, where $a_1, a_2, a_3 \in \{0, 1, \ldots, N\}$, and the players write bits on a common blackboard according to a deterministic protocol; the output is determined by the blackboard. For $\mathrm{EXACTLY}_N(a_1, a_2, a_3) = [a_1 + a_2 + a_3 = N]$, the deterministic communication complexity $D_3(\mathrm{EXACTLY}_N)$ tends to infinity as $N \to \infty$, and $D_3(\mathrm{EXACTLY}_N) = O(\sqrt{\log N})$.

## Expansion

A protocol of cost $c$ partitions the inputs into at most $2^c$ cylinder intersections, sets of the form $\{(a_1, a_2, a_3) : (a_2, a_3) \in Z_1,\ (a_1, a_3) \in Z_2,\ (a_1, a_2) \in Z_3\}$. Colour each point $(a, b)$ of the triangle $a + b \le N$ by the transcript on the solution $(a, b, N - a - b)$. If three solutions $(a, b, c)$, $(a + d, b, c - d)$ and $(a, b + d, c - d)$ with $d > 0$ receive the same transcript, then the triple $(a, b, c - d)$ also lies in the same cylinder intersection: its projection to coordinates $\{2, 3\}$ is $(b, c - d)$, supplied by the second solution; to $\{1, 3\}$ it is $(a, c - d)$, supplied by the third; and to $\{1, 2\}$ it is $(a, b)$, supplied by the first. So the protocol accepts $(a, b, c - d)$, although its sum is $N - d \ne N$. Hence the colouring has no monochromatic corner $\{(a, b), (a + d, b), (a, b + d)\}$, and the multidimensional van der Waerden (Gallai) theorem forces $c \to \infty$. The upper bound colours points using Behrend-type sets without three-term progressions.

Key unstated prerequisites needed before this node is ready for formalization:

- Cylinder intersections and their role in number-on-forehead protocols.
- Corner-free colourings and the Gallai (multidimensional van der Waerden) theorem.
- Behrend's construction of large sets without three-term arithmetic progressions.

## Depends on

None.

## Proof depends on

- [Rank lower bound for the communication complexity](../deterministic-communication-protocols/rank-le-two-pow-comm-complexity.md)

## Sources

- A. K. Chandra, M. L. Furst and R. J. Lipton, "Multi-party protocols", Proceedings of the 15th Annual ACM Symposium on Theory of Computing (STOC 1983), 94–99, [doi:10.1145/800061.808737](https://doi.org/10.1145/800061.808737) (main theorems on $\mathrm{EXACTLY}_N$).
