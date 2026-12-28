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

This node is still to be broken down. The proof reduces from two-counter machines: from a machine $\mathcal M$ it builds a three-player game $\mathcal G_{\mathcal M}$ out of an initial gadget, one gadget for each state of $\mathcal M$ and one for each transition, such that $\mathcal G_{\mathcal M}$ has a $0$-optimal Nash equilibrium from its initial state exactly when $\mathcal M$ has a valid computation that never ends (Proposition 12). A configuration of $\mathcal M$ is encoded by the expected payoffs that an equilibrium from the gadget of its state gives to players $1$ and $2$, and at every terminal state these two players' rewards add up to $8$. A good expansion states and links:

- the restriction to deterministic deviations in games with nonnegative rewards (Section 3.1, Proposition 6);
- the one-stage games and the $k$-action matching-pennies games used as building blocks (Sections 3.2 and 3.3, Lemmas 7 and 8);
- the modules that update the encoded values (Section 4) and those that compare them, the testing game and the counting modules (Section 5, Lemma 11);
- Proposition 12 itself.

## Sources

- Patricia Bouyer, Nicolas Markey and Daniel Stan, "Mixed Nash Equilibria in Concurrent Terminal-Reward Games", in *34th International Conference on Foundation of Software Technology and Theoretical Computer Science (FSTTCS 2014)*, Leibniz International Proceedings in Informatics 29, Schloss Dagstuhl, 2014, pp. 351–363, doi:[10.4230/LIPIcs.FSTTCS.2014.351](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351): Definition 4 and the definition of $0$-optimal equilibria after it (p. 355); Section 6, Proposition 12 and Theorem 13 (p. 360), with the tools of Sections 3–5 (pp. 355–359); Corollaries 15–17 (p. 361).
