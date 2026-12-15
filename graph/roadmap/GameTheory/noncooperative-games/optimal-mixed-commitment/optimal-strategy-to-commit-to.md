# Optimal mixed strategy to commit to

Let $M$ and $N$ be the sets of pure strategies of the leader (player 1, the rows) and of the follower (player 2, the columns) of a bimatrix game, let $\Delta(M)$ be the set of mixed strategies of the leader (probability vectors on $M$), and let $A, B \in \mathbb{R}^{M \times N}$ be the payoff matrices of the leader and of the follower. The page assumes that $M$ and $N$ are finite and nonempty. The leader commits to a mixed strategy $x \in \Delta(M)$, and the follower plays a [pure best response](../bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md) to $x$, one of the columns $j \in N$ that maximize $(x^{\mathsf T} B)_j = \sum_{i \in M} x_i B_{ij}$; their set is written $\mathrm{BR}(x)$. Ties among them are broken in the leader's favour: the value to the leader of committing to $x$ is

$$v(x) = \max_{j \in \mathrm{BR}(x)} (x^{\mathsf T} A)_j,$$

where $(x^{\mathsf T} A)_j = \sum_{i \in M} x_i A_{ij}$ is the leader's [expected payoff](../bimatrix-games-and-the-lemke-howson-algorithm/bilin-payoff.md) $x^{\mathsf T} A e_j$ when the follower plays the pure strategy $j$, written $e_j$ as a mixed strategy. A mixed strategy $x^* \in \Delta(M)$ is an *optimal mixed strategy to commit to* when $v(x^*) \ge v(x)$ for every $x \in \Delta(M)$.

## Remarks

Conitzer and Sandholm write: "In a normal-form game, every player $i \in \{1, \ldots, n\}$ has a set of pure strategies (or actions) $S_i$, and a utility function $u_i : S_1 \times S_2 \times \ldots \times S_n \to \mathbb{R}$" (§2.1, p. 83), and "an optimal strategy to commit to in a 2-player game is a strategy $s \in S'$ that maximizes $\max_{t \in BR(s)} u_l(s, t)$, where $BR(s) = \arg\max_{t \in T} u_f(s, t)$", with "$S' = \Delta(S)$, the set of probability distributions over $S$, for the case of commitment to mixed strategies" (§2.1, p. 84). Letchford, Conitzer and Munagala write, of a leader's mixed strategy $\sigma$: "$\mathrm{BR}(\theta, \sigma) \in \arg\max_{a_f \in A_f} \sum_{a_l \in A_l} \sigma(a_l) u_f(\theta, a_l, a_f)$" and "the leader's expected utility is $\sum_{a_l \in A_l} \sigma(a_l) u_l(a_l, \mathrm{BR}(\theta, \sigma))$", where "a normal-form game is the special case where there is only a single type" (§2.1, p. 4 of the copy read). The page adds the assumption that $M$ and $N$ are finite and nonempty.

The source's claims beyond the statement above. Conitzer and Sandholm write: "(We note that replacing $T$ by $\Delta(T)$ makes no difference in this definition.)" (§2.1, p. 84). For their example game, whose matrix entries "give the row and column player's utilities (in that order)" (§2.1, p. 83),

$$\begin{array}{cc} 2, 1 & 4, 0 \\ 1, 0 & 3, 1 \end{array}$$

they write: "If we were to assume the opposite, then there would not exist an optimal strategy for the row player in the example game: the row player would play the bottom strategy with probability $p = 1/2 + \epsilon$ with $\epsilon > 0$, and the smaller $\epsilon$, the better the utility for the row player." (§2.1, p. 84). That an optimal mixed strategy to commit to exists under the page's tie-breaking is [The best feasible linear program gives an optimal mixed strategy to commit to](best-feasible-program-gives-an-optimal-commitment.md).

## Depends on

- [Pure best responses of player 2](../bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md)
- [Expected payoffs in a bimatrix game](../bimatrix-games-and-the-lemke-howson-algorithm/bilin-payoff.md)

## Sources

- V. Conitzer and T. Sandholm, "Computing the optimal strategy to commit to", *Proceedings of the 7th ACM Conference on Electronic Commerce (EC '06)*, ACM, 2006, pp. 82–90, doi:10.1145/1134707.1134717, §2.1, pp. 83–84. Read in the authors' copy, <https://users.cs.duke.edu/~conitzer/commitEC06.pdf>, whose nine unnumbered pages are taken as pp. 82–90.
- J. Letchford, V. Conitzer and K. Munagala, "Learning and approximating the optimal strategy to commit to", *Algorithmic Game Theory (SAGT 2009)*, Lecture Notes in Computer Science 5814, Springer, 2009, pp. 250–262, doi:10.1007/978-3-642-04645-2_23, §1 (ties broken in the leader's favour, p. 2 of the copy read) and §2.1 (p. 4). Read in the authors' copy, <https://users.cs.duke.edu/~conitzer/learningSAGT09.pdf>, whose pages are numbered here from 1.
