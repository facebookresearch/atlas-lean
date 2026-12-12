# Hart-Mas-Colell stochastic uncoupled dynamics

Hart and Mas-Colell showed that uncoupled learning, where each player's behavior depends only on her own payoffs, can reach Nash equilibrium almost surely once randomization and some recall or memory are allowed, while one period of recall is not enough.

**Setting.** A stage game has $N\ge 2$ players with finite action sets $A_i$ and payoffs $u_i:A\to\mathbb{R}$, $A=\prod_i A_i$; it is repeated with standard monitoring. A strategy of player $i$ maps histories to mixed actions; it has $R$-recall if it depends only on the last $R$ action profiles, and is stationary if this dependence does not change with calendar time. A strategy mapping assigns a profile to each game $U=(u_1,\dots,u_N)$ (with $N$ and the $A_i$ fixed) and is uncoupled if player $i$'s strategy depends only on $u_i$. Play converges almost surely to pure Nash equilibria if almost every play path eventually repeats a pure Nash equilibrium forever.

**Theorem (Hart and Mas-Colell 2006).**

- No uncoupled, stationary, 1-recall strategy mapping guarantees almost sure convergence of play to pure Nash equilibria in all games that have them.
- There exist uncoupled, stationary, 2-recall strategy mappings that guarantee almost sure convergence of play to pure Nash equilibria in every game that has one.
- For general games, where equilibria may be mixed, longer finite recall yields uncoupled stationary mappings under which the long-run empirical distribution of play converges almost surely to approximate equilibria, and finite memory (finite-state automata) yields almost sure convergence of the period-by-period behavior to approximate Nash equilibria, for any prescribed approximation level.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Impossibility: in a nongeneric two-player game and a generic three-player game, uncoupledness and 1-recall force best-replying players to stay put, so the unique pure equilibrium is unreachable.
- Possibility with 2-recall: a player repeats her action if the last two profiles coincide and she is best replying, and otherwise randomizes with full support; equilibria are absorbing and reached with positive probability from every state.
- Mixed case: exhaustive experimentation over a finite grid of mixed actions, with statistical tests run over blocks, implemented by finite-state automata.

## Sources

- Hart, S., and Mas-Colell, A. (2006). Stochastic uncoupled dynamics and Nash equilibrium. Games and Economic Behavior 57, 286-303. [doi:10.1016/j.geb.2005.09.007](https://doi.org/10.1016/j.geb.2005.09.007)
