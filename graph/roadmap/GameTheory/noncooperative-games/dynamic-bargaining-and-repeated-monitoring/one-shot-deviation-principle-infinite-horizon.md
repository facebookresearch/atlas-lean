# One-shot deviation principle for infinite-horizon games

1. (Multistage games with observed actions.) Consider a game played in stages $t=0,1,2,\dots$, in which at each stage the players choose actions simultaneously from sets that may depend on the history, a player who does not move having a single available action, and all actions chosen are observed before the next stage. A game that ends after finitely many stages is treated as continuing with single available actions only. Each player $i$ has a real payoff $u_i(h)$ for every infinite play $h$, and the game is **continuous at infinity**: for every player $i$,

    $$
    \lim_{t\to\infty}\ \sup\bigl\lbrace |u_i(h)-u_i(h')| : h \text{ and } h' \text{ agree in stages } 0,\dots,t\bigr\rbrace=0.
    $$

    A **one-shot deviation** of player $i$ from a strategy profile after a finite history changes her action at the first stage after that history only and follows her strategy thereafter. Then a strategy profile is a subgame-perfect equilibrium, that is, induces a Nash equilibrium after every finite history, if and only if no player gains by a one-shot deviation after any finite history.

2. (Repeated games with imperfect public monitoring.) In the [repeated game with imperfect public monitoring](repeated-game-with-public-monitoring.md), a profile of public strategies is a perfect public equilibrium if and only if, after every public history, no player gains by a one-shot deviation: choosing a different action in the current period and following her public strategy thereafter.

## Depends on

- [Repeated game with imperfect public monitoring](repeated-game-with-public-monitoring.md)

## Expansion

A proof must show that if some player gains by deviating after some history, then by continuity at infinity, or in item 2 by discounting and the boundedness of stage payoffs, she also gains by a deviation that differs from her strategy at only finitely many stages; and that, among such deviations, a backward induction from the last stage at which the deviation differs yields a profitable deviation at a single stage after a single history. The converse direction is immediate, since a one-shot deviation is a deviation.

## Sources

- Drew Fudenberg and Jean Tirole, *Game Theory*, MIT Press, 1991, Section 4.2 (the one-stage deviation principle for multistage games with observed actions that are continuous at infinity).
- George J. Mailath and Larry Samuelson, *Repeated Games and Reputations: Long-Run Relationships*, Oxford University Press, 2006, Section 2.2, Proposition 2.2.1 (perfect monitoring), and Section 7.1, Proposition 7.1.1 (perfect public equilibria under imperfect public monitoring).
