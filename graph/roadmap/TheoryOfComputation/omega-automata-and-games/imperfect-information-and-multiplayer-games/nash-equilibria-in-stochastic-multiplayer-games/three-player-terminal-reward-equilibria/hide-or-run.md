# The hide-or-run game has no Nash equilibrium

At the initial state of the two-player hide-or-run game, player $0$ chooses **hide** or **run**
and player $1$ simultaneously chooses **wait** or **shoot**. Hiding while the other player
waits returns to the initial state. Running against a shot ends play with rewards $(-1,1)$;
hiding against a shot or running against a wait ends play with rewards $(1,-1)$. A play that
never leaves the initial state pays $(0,0)$. In each pair the first reward belongs to player
$0$. From the initial state this game has no Nash equilibrium, even allowing each player's
action distribution to depend on the whole history of visited states.

## Depends on

- [Concurrent terminal-reward games and Nash equilibria with state-based strategies](../concurrent-terminal-reward-games-with-state-based.md)

## Proof depends on

- [Player 0 can guarantee a payoff arbitrarily close to one](hide-or-run-payoff-guarantee.md)

## Sources

- P. Bouyer, N. Markey and D. Stan, [*Mixed Nash Equilibria in Concurrent Terminal-Reward Games*](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351), FSTTCS 2014, §3.4, Figure 4(a) and Lemma 9 (pp. 356–357); the payoff of a nonterminating run is specified in Definition 3 (p. 354).
