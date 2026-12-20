# Three-player terminal-reward equilibria

Can three players choose strategies so that none gains by deviating alone? In these finite
concurrent games the next state is determined by the players' simultaneous actions. A player
may randomize after any history of visited states but does not observe the actions played.
Reaching a terminal state pays its assigned reward; never reaching one pays zero.

Bouyer, Markey and Stan distinguish two existence questions. With nonnegative terminal rewards,
it is undecidable whether there is a Nash equilibrium that gives player $0$ the largest terminal
reward available to that player. Their result with the constraint holds even for rewards in
$\{0,1\}$ (2014, Corollary 16). When terminal rewards may have either sign, even existence
**without** a payoff constraint is undecidable (Corollary 14). The hide-or-run game connects
the two questions.

## The reduction

- [What it means for a Nash equilibrium to be 0-optimal](zero-optimality.md)
- [An equilibrium remains an equilibrium after an enabled continuation](enabled-continuations.md)
- [Player 0 can guarantee a payoff arbitrarily close to one in hide-or-run](hide-or-run-payoff-guarantee.md)
- [The hide-or-run game has no Nash equilibrium](hide-or-run.md)
- [Removing the 0-optimality constraint](removing-zero-optimality.md)
- [Simulating a two-counter machine by a three-player game](counter-machine-simulation.md)
- [Undecidability with nonnegative rewards and a payoff constraint](constrained-existence.md)
- [Undecidability without a payoff constraint](unconstrained-existence.md)

## Scope

The 2016 paper contrasts the three-player result with the [fourteen-player result with visible
actions](../existence-of-nash-equilibria-in-concurrent-termi.md) and with the decidability of
pure-equilibrium existence in deterministic terminal-reward games. In 2014 the authors left the
two-player constrained decision question open, including for terminal reachability; they also
asked whether nonnegative terminal rewards always admit an equilibrium in the two-player case
(§7). These are historical questions, not consequences of the three-player theorem.

The 2016 paper also studies a different solution concept: for each proposed unilateral
deviation there must be a nearby deviation that does not improve the player's payoff. For every
positive perturbation radius it proves existence of a stationary equilibrium in that sense.
Its PSPACE decision theorem concerns stationary equilibria with prescribed payoff bounds,
nonnegative rewards and a fixed bound on the number of actions; it does not decide ordinary
Nash equilibrium existence.

## Sources

- Patricia Bouyer, Nicolas Markey and Daniel Stan, [*Mixed Nash Equilibria in Concurrent Terminal-Reward Games*](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351), FSTTCS 2014, LIPIcs 29, pp. 351–363; §§2–3, 6–7, especially Theorem 13 and Corollaries 14 and 16.
- Patricia Bouyer, Nicolas Markey and Daniel Stan, [*Stochastic Equilibria under Imprecise Deviations in Terminal-Reward Concurrent Games*](https://doi.org/10.4204/EPTCS.226.5), EPTCS 226 (2016), pp. 61–75, [open text](https://arxiv.org/pdf/1609.04089v1); §§2.3–2.4, Theorem 5, Definition 6, Theorem 7 and its proof, and Theorem 25.
