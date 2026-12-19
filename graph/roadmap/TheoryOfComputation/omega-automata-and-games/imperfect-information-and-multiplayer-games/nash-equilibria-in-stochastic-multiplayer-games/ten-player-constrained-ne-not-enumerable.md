# Constrained Nash equilibrium is not recursively enumerable for ten-player simple stochastic games

The input is a finite turn-based game with an initial vertex, ten players, rational transition probabilities at chance vertices, and a set of winning terminal vertices for each player. A player's payoff is the probability of reaching one of that player's winning terminals. Given rational vectors $x,y\in[0,1]^{10}$, **NE** asks whether there is a Nash equilibrium whose payoff lies between $x$ and $y$ componentwise. **PureNE** asks the same question with a pure equilibrium profile: every player chooses one successor at each history. In both problems no player may improve by any unilateral deviation, and there is no bound on memory.

Neither decision problem is recursively enumerable, even for the fixed bounds $x=(1,0,\ldots,0)$ and $y=(1,\ldots,1)$: only player $0$ is required to win almost surely. Thus there is no algorithm that accepts exactly the yes-instances of either problem, and in particular neither is decidable.

## Proof sketch

Ummels and Wojtczak reduce non-halting for deterministic two-counter machines to this fixed-payoff question. For a machine that runs forever, the constructed game has a pure equilibrium meeting the bounds. If even an unrestricted equilibrium meets them, the machine runs forever. The same computable map therefore gives the lower bound for both problems.

## Depends on

- [Stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Non-halting of deterministic two-counter machines is not recursively enumerable](two-counter-nonhalting-not-enumerable.md)
- [The reduction from infinite computation to almost-sure winning equilibria](infinite-run-equilibrium-reduction.md)
- [Recognizability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Sources

- M. Ummels and D. Wojtczak, [“The complexity of Nash equilibria in stochastic multiplayer games”](https://arxiv.org/pdf/1109.4017v2#page=27), *Logical Methods in Computer Science* 7(3:20), 2011, §4, p. 19 (thresholds and qualitative variant), and §4.3, Theorem 4.9 and its proof, pp. 27–31.
