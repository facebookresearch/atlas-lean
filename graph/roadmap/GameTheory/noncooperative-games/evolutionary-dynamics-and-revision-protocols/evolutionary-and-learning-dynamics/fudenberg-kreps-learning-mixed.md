# Fudenberg-Kreps learning mixed equilibria

Fudenberg and Kreps showed that when payoffs carry small random shocks, fictitious-play learners in a 2x2 game with a unique, completely mixed equilibrium converge to the corresponding perturbed equilibrium, a learning foundation for mixed strategies.

**Setting.** Two players each have two actions, and the stage game has a unique Nash equilibrium $x^*$, which is completely mixed (as in matching pennies). Each period, each player's payoffs are perturbed by independent private shocks of scale $\eta>0$ drawn from a fixed continuous distribution; a player observes her own shock and plays a best response to the empirical frequency of the opponent's past actions (fictitious play beliefs with positive initial weights). Integrating over shocks yields smooth choice probabilities $\tilde B^\eta_i$, and a perturbed equilibrium is a fixed point $x^\eta=(\tilde B^\eta_1(x^\eta_2),\tilde B^\eta_2(x^\eta_1))$.

**Theorem (Fudenberg and Kreps 1993).** For each noise scale $\eta>0$ satisfying the paper's regularity conditions, the perturbed equilibrium $x^\eta$ is unique, and with probability one the players' beliefs (the empirical frequencies) and their intended mixed strategies converge to $x^\eta$. Moreover $x^\eta\to x^*$ as $\eta\to 0$.

**Conventions.** Intended play is a player's ex ante choice distribution before her shock is realized; by purification it approximates the mixed equilibrium when the noise is small.

## Depends on

None.

## Proof depends on

None.

## Expansion

- In such games one player's perturbed best response is increasing and the other's decreasing in the opponent's mixture, so the perturbed equilibrium is unique.
- The belief process is a stochastic approximation of the planar ODE $\dot z_i=\tilde B^\eta_i(z_{-i})-z_i$, whose divergence is $-2$; Bendixson's criterion excludes cycles, and with the unique rest point the ODE converges globally.
- Standard stochastic approximation arguments then give almost sure convergence, and continuity in $\eta$ gives $x^\eta\to x^*$.

## Sources

- Fudenberg, D., and Kreps, D. M. (1993). Learning mixed equilibria. Games and Economic Behavior 5, 320-367. [doi:10.1006/game.1993.1021](https://doi.org/10.1006/game.1993.1021)
