# The linear program of a follower pure strategy

Let $M$, $N$, $\Delta(M)$, $A$ and $B$ be as for an [optimal mixed strategy to commit to](optimal-strategy-to-commit-to.md), with $M$ and $N$ finite and nonempty. For a pure strategy $j \in N$ of the follower, the [linear program](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-program.md) $\mathrm{LP}_j$ of $j$, in the variables $x = (x_i)_{i \in M}$, is

$$
\begin{aligned}
\text{maximize} \quad & \sum_{i \in M} x_i A_{ij} \\
\text{subject to} \quad & \sum_{i \in M} x_i B_{ij} \ge \sum_{i \in M} x_i B_{ij'} \quad \text{for all } j' \in N, \\
& \sum_{i \in M} x_i = 1, \qquad x_i \ge 0 \quad \text{for all } i \in M.
\end{aligned}
$$

Its feasible points are the mixed strategies $x \in \Delta(M)$ to which $j$ is a [pure best response](../bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md) of the follower, and its objective at such an $x$ is the leader's payoff $(x^{\mathsf T} A)_j$ when the follower plays $j$. The program is *feasible* when it has a feasible point; an *optimal solution* is a feasible point at which the objective is largest among feasible points, and the *optimum* is the objective's value there.

## Remarks

The source's claims beyond the statement above. The page follows the program displayed by Letchford, Conitzer and Munagala, which has the best-response constraints, the constraint that the probabilities sum to $1$ and the constraints that they are nonnegative (§2.2, p. 4 of the copy read). The program displayed by Conitzer and Sandholm has the best-response constraints and the constraint $\sum_{s \in S} p_s = 1$ but no constraint $p_s \ge 0$, while their text describes it as computing, for each pure follower strategy $t$, a mixed strategy of the leader to which $t$ is a best response of the follower and which, under that constraint, maximizes the leader's utility (proof of Theorem 2, §2.3, p. 85).

## Depends on

- [Optimal mixed strategy to commit to](optimal-strategy-to-commit-to.md)
- [Linear program](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-program.md)
- [Pure best responses of player 2](../bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md)

## Proof depends on

None.

## Sources

- V. Conitzer and T. Sandholm, "Computing the optimal strategy to commit to", *Proceedings of the 7th ACM Conference on Electronic Commerce (EC '06)*, ACM, 2006, pp. 82–90, doi:10.1145/1134707.1134717, proof of Theorem 2 in §2.3, p. 85. Read in the authors' copy, <https://users.cs.duke.edu/~conitzer/commitEC06.pdf>, whose nine unnumbered pages are taken as pp. 82–90.
- J. Letchford, V. Conitzer and K. Munagala, "Learning and approximating the optimal strategy to commit to", *Algorithmic Game Theory (SAGT 2009)*, Lecture Notes in Computer Science 5814, Springer, 2009, pp. 250–262, doi:10.1007/978-3-642-04645-2_23, §2.2 (p. 4 of the copy read). Read in the authors' copy, <https://users.cs.duke.edu/~conitzer/learningSAGT09.pdf>, whose pages are numbered here from 1.
