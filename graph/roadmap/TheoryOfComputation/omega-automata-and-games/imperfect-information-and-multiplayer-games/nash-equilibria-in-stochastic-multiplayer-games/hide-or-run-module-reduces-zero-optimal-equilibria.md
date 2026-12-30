# A hide-or-run module reduces 0-optimal equilibria to equilibria

Whether a concurrent terminal-reward game has a Nash equilibrium giving player 0 her largest reward reduces to whether a computable modified game has any Nash equilibrium at all.

In a deterministic [concurrent game with terminal-reward payoffs](concurrent-terminal-reward-games-with-state-based.md) with players $0, 1, \dots$, an initial state $s_0$ and largest terminal reward $1$ for player $0$, a Nash equilibrium from $s_0$ is *$0$-optimal* if player $0$'s expected payoff under it is $1$.

**Lemma (Bouyer, Markey and Stan).** Let $\mathcal G$ be a deterministic concurrent game with at least two players, rational terminal-reward payoffs, initial state $s_0$, and largest terminal reward $1$ for player $0$. One can compute a deterministic concurrent game $\mathcal G'$ with rational terminal-reward payoffs, the same players and an initial state $s'_0$ such that $\mathcal G'$ has a Nash equilibrium from $s'_0$ exactly when $\mathcal G$ has a $0$-optimal Nash equilibrium from $s_0$.

## Remarks

The source's claims beyond the statement above. The game $\mathcal G'$ adds to $\mathcal G$ a copy of the two-player hide-or-run game of de Alfaro, Henzinger and Kupferman, which has no Nash equilibrium by Lemma 9 (Fig. 4a, pp. 356–357), and a new initial state from which the play either continues into $\mathcal G$ or stops into that copy (Fig. 5, p. 357). Any game without Nash equilibria in which player $0$ can secure an expected payoff of at least $1 - \varepsilon$ for every $\varepsilon > 0$ may take the place of the hide-or-run game, for instance a game with limit-average payoffs and nonnegative rewards (remark after Lemma 10, p. 357).

## Depends on

- [Concurrent terminal-reward games with state-based strategies](concurrent-terminal-reward-games-with-state-based.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Dependencies not recorded.

## Expansion

This node is still to be broken down. Its proof is not in the source read here: the paper gives only sketches of proofs and refers, for full details, to its full version, the research report LSV-14-11 of the Laboratoire Spécification et Vérification, ENS Cachan (October 2014) (Section 1, p. 353). A good expansion also links a page for Lemma 9, that the hide-or-run game has no Nash equilibrium (Fig. 4a, pp. 356–357), which the paper likewise states without proof.

## Sources

- Patricia Bouyer, Nicolas Markey and Daniel Stan, "Mixed Nash Equilibria in Concurrent Terminal-Reward Games", in *34th International Conference on Foundation of Software Technology and Theoretical Computer Science (FSTTCS 2014)*, Leibniz International Proceedings in Informatics 29, Schloss Dagstuhl, 2014, pp. 351–363, doi:[10.4230/LIPIcs.FSTTCS.2014.351](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351): Definition 4 and the definition of $0$-optimal equilibria after it (p. 355), and Section 3.4, the restriction to games in which the largest terminal reward of player $0$ is $1$, Lemma 9 with Fig. 4a (pp. 356–357), and Lemma 10 with Fig. 5 and the remark after it (p. 357).
