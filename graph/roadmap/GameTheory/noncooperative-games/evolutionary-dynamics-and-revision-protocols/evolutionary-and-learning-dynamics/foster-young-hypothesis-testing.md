# Foster-Young learning by hypothesis testing

Foster and Young showed that players who almost best respond to hypotheses about opponents, test them against recent play and replace rejected ones at random, play an approximate equilibrium of the repeated game most of the time, with no prior knowledge of opponents' payoffs.

**Setting.** A finite stage game $G$ is repeated infinitely often with perfect monitoring of actions; each player knows only her own payoffs. At each time every player holds a hypothesis about the opponents' repeated-game strategies (from a class of simple, bounded-recall strategies) and uses a smoothed $\varepsilon$-best reply to it. Every so often she tests the hypothesis by comparing its predictions with the opponents' recent actions; if the discrepancy exceeds a tolerance, she rejects it (with some probability) and adopts a new hypothesis drawn from a fixed full-support distribution over the class.

**Theorem (Foster and Young 2003).** For every finite stage game and every $\varepsilon>0$ there are parameters of the procedure (smoothing level, test length, tolerance, rejection probability) such that, if all players use hypothesis testing with these parameters, then at least a fraction $1-\varepsilon$ of the time $t$ the players' strategies constitute an $\varepsilon$-equilibrium of the repeated game from $t$ on; moreover the strategies are close to subgame perfect for long stretches of time.

**Conventions.** Fractions of time are long-run proportions of periods. Players need no knowledge, even probabilistic, of opponents' strategies or payoffs.

## Depends on

None.

## Proof depends on

None.

## Expansion

- When every player's hypothesis is nearly correct, play is an approximate equilibrium and tests are passed with high probability, so such configurations persist for long periods.
- When some hypothesis is wrong, the discrepancy is detected within a test cycle and a fresh random hypothesis is drawn; random search reaches a nearly correct joint configuration with probability bounded below.
- An ergodic comparison of expected sojourn times yields the $1-\varepsilon$ proportion bound.

## Sources

- Foster, D. P., and Young, H. P. (2003). Learning, hypothesis testing, and Nash equilibrium. Games and Economic Behavior 45, 73-96. [doi:10.1016/s0899-8256(03)00025-3](https://doi.org/10.1016/s0899-8256(03)00025-3)
