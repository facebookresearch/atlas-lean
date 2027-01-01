# Existence of 0-optimal Nash equilibria in three-player terminal-reward games is undecidable

Whether a three-player concurrent game with nonnegative terminal rewards has a Nash equilibrium in which player 0 gets her largest reward is undecidable.

In a deterministic [concurrent game with terminal-reward payoffs](concurrent-terminal-reward-games-with-state-based.md) with players $0, 1, 2$ and an initial state $s_0$, a Nash equilibrium from $s_0$ is *$0$-optimal* if player $0$'s expected payoff under it equals her largest terminal reward, or $0$ if the game has no final state.

**Theorem (Bouyer, Markey and Stan).** The following problem is undecidable: given a deterministic concurrent game with three players, nonnegative rational terminal-reward payoffs and an initial state $s_0$, does it have a $0$-optimal Nash equilibrium from $s_0$ in mixed strategies, where each strategy may depend on the whole history of states visited so far, in order, but not on the actions played?

## Remarks

The source's claims beyond the statement above. The problem remains undecidable for terminal-reachability payoffs, that is, rewards in $\{0, 1\}$ (Corollary 16, p. 361). Whether a three-player game with nonnegative terminal rewards has a Nash equilibrium whose social welfare, the total of the expected payoffs of the players, is at least a given bound is also undecidable (Corollary 15, p. 361). For safety objectives, deciding whether a three-player game has a Nash equilibrium that assigns payoff $0$ to player $0$ is undecidable, although every safety game has a Nash equilibrium (Corollary 17 and the paragraph before it, p. 361).

## Depends on

- [Concurrent terminal-reward games with state-based strategies](concurrent-terminal-reward-games-with-state-based.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

This node is still to be broken down. A good expansion states and links Proposition 12 (p. 360): a two-counter machine has an infinite valid computation exactly when the three-player game built from it has a $0$-optimal Nash equilibrium from its initial state.

## Sources

- Patricia Bouyer, Nicolas Markey and Daniel Stan, "Mixed Nash Equilibria in Concurrent Terminal-Reward Games", in *34th International Conference on Foundation of Software Technology and Theoretical Computer Science (FSTTCS 2014)*, Leibniz International Proceedings in Informatics 29, Schloss Dagstuhl, 2014, pp. 351–363, doi:[10.4230/LIPIcs.FSTTCS.2014.351](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351): Definition 4 and the definition of $0$-optimal equilibria after it (p. 355); Section 6, Proposition 12 and Theorem 13 (p. 360), with the tools of Sections 3–5 (pp. 355–359); Corollaries 15–17 (p. 361).
