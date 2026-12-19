# Commitment is worth at least any Nash equilibrium

Let $A, B$ be real $M \times N$ payoff matrices of a bimatrix game, with $M$ and $N$ finite and nonempty, $A$ for the leader (rows) and $B$ for the follower (columns). The leader commits to a mixed strategy $x$, and the follower plays a pure [best response](bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md) $j$ to $x$; the [commitment payoffs](stackelberg-commitment/commitment-payoffs.md) are the resulting leader payoffs $(x^\top A)_j$, over all mixed $x$ and pure best responses $j$ to $x$, so maximizing over them is leader-favourable tie-breaking. Then the set of commitment payoffs has a greatest element $v$, and $v \ge x^{*\top} A y^*$, the leader's [expected payoff](bimatrix-games-and-the-lemke-howson-algorithm/bilin-payoff.md), for every [mixed Nash equilibrium](bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md) $(x^*, y^*)$ of the simultaneous game.

## Related topics

- [Optimal mixed strategy to commit to (two-player normal form)](optimal-mixed-strategy-to-commit-to.md): in a bimatrix game with rational payoffs and ties broken in the leader's favour, an optimal mixed strategy to commit to exists and is found by one linear program per follower pure strategy, in time polynomial in the explicit size.

## Sources

- B. von Stengel and S. Zamir, "Leadership games with convex strategy sets", *Games and Economic Behavior* 69(2) (2010), 446–457, Proposition 6 applied to mixed extensions of bimatrix games in Corollary 8.
- V. Conitzer and T. Sandholm, *Computing the optimal strategy to commit to*, ACM EC 2006, Section 1 (commitment can only help the leader under favourable tie-breaking), and Section 2.1 and the proof of Theorem 2 in Section 2.3 (the commitment value and its attainment). <https://users.cs.duke.edu/~conitzer/commitEC06.pdf>
