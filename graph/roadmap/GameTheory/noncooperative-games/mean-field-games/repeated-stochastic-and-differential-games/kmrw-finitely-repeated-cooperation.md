# Kreps-Milgrom-Roberts-Wilson rational cooperation

A small probability that a player is committed to tit-for-tat makes rational players cooperate in the finitely repeated prisoners' dilemma for all but a bounded number of stages, however long the horizon.

**Setting.** The prisoners' dilemma with actions $C$ and $D$ and payoffs $g(C,C)=(\alpha,\alpha)$, $g(D,D)=(0,0)$, $g(C,D)=(\beta,\gamma)$, $g(D,C)=(\gamma,\beta)$, where $\beta<0<\alpha<\gamma$ and $\beta+\gamma<2\alpha$. It is repeated for $T\ge 1$ stages with perfect monitoring and undiscounted total payoffs. With prior probability $\delta\in(0,1)$, player 2 is a tit-for-tat type who cooperates at stage 1 and thereafter copies player 1's previous action; otherwise player 2 is rational with the payoffs above. Player 1 is rational.

**Theorem (Kreps-Milgrom-Roberts-Wilson 1982).** There is $M$, depending on $\delta$ and the payoffs but not on $T$, such that for every $T$ and every sequential equilibrium of the $T$-stage game, the number of stages at which either player plays $D$ along the equilibrium play is at most $M$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- If player 1 defects early, the rational type of player 2 is revealed only through defection, and player 1 forfeits the gains from the reputation of tit-for-tat.
- Player 1 can mimic cooperation and secure, against tit-for-tat, a payoff that grows linearly in remaining stages; so long cooperation phases are optimal until near the end.
- The rational player 2 imitates tit-for-tat while the posterior on the commitment type stays positive, since revealing triggers defection by player 1.
- Bayesian updating bounds the number of stages in which defection can occur with positive probability by a constant depending only on $\delta$ and payoffs.

## Sources

- Kreps, D. M., Milgrom, P., Roberts, J., and Wilson, R. (1982). Rational cooperation in the finitely repeated prisoners' dilemma. Journal of Economic Theory 27, 245-252. [doi:10.1016/0022-0531(82)90029-1](https://doi.org/10.1016/0022-0531(82)90029-1)
