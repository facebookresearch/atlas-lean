# Optimal mixed strategy to commit to

Let $M$ and $N$ be the sets of pure strategies of the leader (player 1, the rows) and of the follower (player 2, the columns) of a bimatrix game, let $\Delta(M)$ be the set of mixed strategies of the leader (probability vectors on $M$), and let $A, B \in \mathbb{R}^{M \times N}$ be the payoff matrices of the leader and of the follower. The page assumes that $M$ and $N$ are finite and nonempty. The leader commits to a mixed strategy $x \in \Delta(M)$, and the follower plays a [pure best response](../bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md) to $x$, one of the columns $j \in N$ that maximize $(x^{\mathsf T} B)_j = \sum_{i \in M} x_i B_{ij}$; their set is written $\mathrm{BR}(x)$. Ties among them are broken in the leader's favour: the value to the leader of committing to $x$ is

$$v(x) = \max_{j \in \mathrm{BR}(x)} (x^{\mathsf T} A)_j,$$

where $(x^{\mathsf T} A)_j = \sum_{i \in M} x_i A_{ij}$ is the leader's [expected payoff](../bimatrix-games-and-the-lemke-howson-algorithm/bilin-payoff.md) $x^{\mathsf T} A e_j$ when the follower plays the pure strategy $j$, written $e_j$ as a mixed strategy. A mixed strategy $x^* \in \Delta(M)$ is an *optimal mixed strategy to commit to* when $v(x^*) \ge v(x)$ for every $x \in \Delta(M)$.

## Remarks

The source's claims beyond the statement above. Conitzer and Sandholm define an optimal strategy to commit to for commitment to pure strategies as well as to mixed strategies, and note that letting the follower use mixed strategies would not change the definition (§2.1, p. 84). Letchford, Conitzer and Munagala define the follower's best response and the leader's expected utility for Bayesian games, a normal-form game being the case of a single follower type (§2.1, p. 4 of the copy read). The page adds the assumption that $M$ and $N$ are finite and nonempty. That an optimal mixed strategy to commit to exists under the page's tie-breaking is [The best feasible linear program gives an optimal mixed strategy to commit to](best-feasible-program-gives-an-optimal-commitment.md). Conitzer and Sandholm observe that if ties were broken against the leader instead, the row player would have no optimal mixed strategy in their example game: committing to the bottom row with probability $1/2 + \epsilon$, $\epsilon > 0$, does better the smaller $\epsilon$ is (§2.1, p. 84). In that game, whose entries give the row player's utility and then the column player's (§2.1, p. 83), the payoffs are

$$\begin{array}{cc} 2, 1 & 4, 0 \\ 1, 0 & 3, 1 \end{array}$$

## Depends on

- [Pure best responses of player 2](../bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md)
- [Expected payoffs in a bimatrix game](../bimatrix-games-and-the-lemke-howson-algorithm/bilin-payoff.md)

## Proof depends on

None.

## Sources

- V. Conitzer and T. Sandholm, "Computing the optimal strategy to commit to", *Proceedings of the 7th ACM Conference on Electronic Commerce (EC '06)*, ACM, 2006, pp. 82–90, doi:10.1145/1134707.1134717, §2.1, pp. 83–84. Read in the authors' copy, <https://users.cs.duke.edu/~conitzer/commitEC06.pdf>, whose nine unnumbered pages are taken as pp. 82–90.
- J. Letchford, V. Conitzer and K. Munagala, "Learning and approximating the optimal strategy to commit to", *Algorithmic Game Theory (SAGT 2009)*, Lecture Notes in Computer Science 5814, Springer, 2009, pp. 250–262, doi:10.1007/978-3-642-04645-2_23, §1 (ties broken in the leader's favour, p. 2 of the copy read) and §2.1 (p. 4). Read in the authors' copy, <https://users.cs.duke.edu/~conitzer/learningSAGT09.pdf>, whose pages are numbered here from 1.
