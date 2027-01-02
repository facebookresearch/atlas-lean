# Existence of Nash equilibria in three-player concurrent terminal-reward games is undecidable

Whether a deterministic concurrent game with three players and terminal-reward payoffs has a Nash equilibrium in mixed strategies that depend only on the history of visited states is undecidable.

**Theorem (Bouyer, Markey and Stan).** The following problem is undecidable: given a deterministic [concurrent game with terminal-reward payoffs](concurrent-terminal-reward-games-with-state-based.md) with three players, rational rewards and an initial state $s_0$, does it have a Nash equilibrium from $s_0$ in mixed strategies, where each strategy may depend on the whole history of states visited so far, in order, but not on the actions played?

Here three is the number of players, and the question is the plain existence of an equilibrium, with no constraint on the payoffs.

## Remarks

The source's claims beyond the statement above. For pure strategies the existence problem is decidable in deterministic terminal-reward games, and as of 2016 it was open whether every two-player game has a Nash equilibrium, even with rewards in $\{0, 1\}$ (Bouyer, Markey and Stan 2016, Section 1, p. 62). The reduction uses terminal rewards of both signs (Bouyer, Markey and Stan 2014, Corollary 14, p. 361). Ummels and Wojtczak had proved [undecidability of the existence question for fourteen-player concurrent games](existence-of-nash-equilibria-in-concurrent-termi.md); hiding the actions from the strategies brings the number of players down to three (Bouyer, Markey and Stan 2016, Section 2.3, p. 65). As of 2016, with nonnegative terminal rewards the undecidability was known only under the extra constraint that player $0$ gets her largest reward, since no game without Nash equilibria was known in that setting (Bouyer, Markey and Stan 2016, Section 2.3, pp. 65–66). To get around undecidability, the 2016 paper relaxes Nash equilibria to equilibria under imprecise deviations, of which stationary ones always exist (Bouyer, Markey and Stan 2016, Theorem 7, p. 67); for nonnegative rewards and action sets of bounded size, whether a stationary one with expected payoffs between given bounds exists can be decided in polynomial space (abstract, p. 61; Theorem 25, p. 74).

## Depends on

- [Concurrent terminal-reward games with state-based strategies](concurrent-terminal-reward-games-with-state-based.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Existence of 0-optimal Nash equilibria in three-player terminal-reward games is undecidable](zero-optimal-equilibria-in-three-player-terminal-reward-games-undecidable.md)
- [A hide-or-run module reduces 0-optimal equilibria to equilibria](hide-or-run-module-reduces-zero-optimal-equilibria.md)

## Sources

- Patricia Bouyer, Nicolas Markey and Daniel Stan, "Mixed Nash Equilibria in Concurrent Terminal-Reward Games", in *34th International Conference on Foundation of Software Technology and Theoretical Computer Science (FSTTCS 2014)*, Leibniz International Proceedings in Informatics 29, Schloss Dagstuhl, 2014, pp. 351–363, doi:[10.4230/LIPIcs.FSTTCS.2014.351](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351): Corollary 14 and its derivation from Theorem 13 and Lemma 10 (pp. 360–361).
- Patricia Bouyer, Nicolas Markey and Daniel Stan, "Stochastic Equilibria under Imprecise Deviations in Terminal-Reward Concurrent Games", Electronic Proceedings in Theoretical Computer Science 226, 2016, pp. 61–75, doi:[10.4204/EPTCS.226.5](https://doi.org/10.4204/EPTCS.226.5); numbering of arXiv:1609.04089v1 ([arXiv](https://arxiv.org/abs/1609.04089v1)): Section 1 (p. 62), and Theorem 5 with the discussion before it in Section 2.3 (pp. 65–66), which states the result as established in the paper above.
