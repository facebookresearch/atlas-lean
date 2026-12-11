# The caller's challenge is invisible to the word generator

In the two-module game of De Crescenzo, La Torre and Velner, player 1 chooses one of two vertices labeled $a_1$ and $a_2$ in the main module. Both vertices lead to the same call of a module $m$. In $m$ all choices belong to player 0: from the entry, player 0 may choose a letter of a finite alphabet $\Sigma$ or go straight to the sink; after each letter, player 0 may choose any next letter or go to the sink.

Fix a modular strategy of player 0. The sequence of letters generated in $m$ is independent of which challenge player 1 chose. In particular, if the generator reaches the sink after spelling a finite word $w$ on one branch, it does so after spelling the same $w$ on the other. The local strategy starts at the same entry in both cases and sees only the history of this activation, not the caller's vertex.

## Depends on

- [Modular strategies on recursive game graphs](modular-games-on-recursive-game-graphs.md)

## Proof depends on

None.

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, [“Visibly Pushdown Modular Games”](https://doi.org/10.4204/EPTCS.161.22), *GandALF 2014*, EPTCS 161, §2, pp. 263–264 (local memory and modular strategies); §3, Figure 2 and the paragraph immediately before Theorem 1, p. 265.
