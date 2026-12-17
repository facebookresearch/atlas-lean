# The best feasible linear program gives an optimal mixed strategy to commit to

Let $M$, $N$, $A$ and $B$ be as for an [optimal mixed strategy to commit to](optimal-strategy-to-commit-to.md), with $M$ and $N$ finite and nonempty, and for each pure strategy $j \in N$ of the follower let $\mathrm{LP}_j$ be the [linear program of $j$](linear-program-of-a-follower-pure-strategy.md). Every feasible $\mathrm{LP}_j$ has an optimal solution. Let $j^* \in N$ be such that $\mathrm{LP}_{j^*}$ is feasible and its optimum is at least the optimum of every feasible $\mathrm{LP}_j$, and let $x^*$ be an optimal solution of $\mathrm{LP}_{j^*}$. Then $x^*$ is an optimal mixed strategy to commit to, and $j^*$ is a [pure best response](../bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md) of the follower to $x^*$ that gives the leader the largest payoff $(x^{*\mathsf T} A)_j$ among the pure best responses $j$ to $x^*$. In particular, an optimal mixed strategy to commit to exists.

## Depends on

- [Optimal mixed strategy to commit to](optimal-strategy-to-commit-to.md)
- [The linear program of a follower pure strategy](linear-program-of-a-follower-pure-strategy.md)
- [Pure best responses of player 2](../bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md)

## Proof depends on

- [Some follower pure strategy has a feasible linear program](some-follower-pure-strategy-has-a-feasible-program.md)
- [Optimal vertices of linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/simplex-algorithm.md)

## Sources

- V. Conitzer and T. Sandholm, "Computing the optimal strategy to commit to", *Proceedings of the 7th ACM Conference on Electronic Commerce (EC '06)*, ACM, 2006, pp. 82–90, doi:10.1145/1134707.1134717, §2.1, p. 84 (an optimal mixed strategy exists when ties are broken in the leader's favour), and proof of Theorem 2 in §2.3, p. 85. Read in the authors' copy, <https://users.cs.duke.edu/~conitzer/commitEC06.pdf>, whose nine unnumbered pages are taken as pp. 82–90.
- J. Letchford, V. Conitzer and K. Munagala, "Learning and approximating the optimal strategy to commit to", *Algorithmic Game Theory (SAGT 2009)*, Lecture Notes in Computer Science 5814, Springer, 2009, pp. 250–262, doi:10.1007/978-3-642-04645-2_23, §2.2 (p. 4 of the copy read). Read in the authors' copy, <https://users.cs.duke.edu/~conitzer/learningSAGT09.pdf>, whose pages are numbered here from 1.
