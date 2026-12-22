# One-shot deviation principle for multistage games continuous at infinity

Consider a game played in stages $t=0,1,2,\dots$, in which at each stage the players choose actions simultaneously from sets that may depend on the history, a player who does not move having a single available action, and all actions chosen are observed before the next stage. A game that ends after finitely many stages is treated as continuing with single available actions only. Each player $i$ has a real payoff $u_i(h)$ for every infinite play $h$, and the game is **continuous at infinity**: for every player $i$,

$$
\lim_{t\to\infty}\ \sup\bigl\lbrace |u_i(h)-u_i(h')| : h \text{ and } h' \text{ agree in stages } 0,\dots,t\bigr\rbrace=0.
$$

A **one-shot deviation** of player $i$ from a strategy profile after a finite history changes her action at the first stage after that history only and follows her strategy thereafter. Then a strategy profile is a subgame-perfect equilibrium, that is, induces a Nash equilibrium after every finite history, if and only if no player gains by a one-shot deviation after any finite history.

This extends the special cases [One-shot deviation principle](../is-subgame-perfect-iff-one-shot.md) (discounted repeated games with perfect monitoring), [The one-shot deviation principle for finite repetitions](../is-subgame-perfect-iff-one-shot-2.md), and [One-shot deviation principle for finite perfect-information games](../../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-information-refinements/one-shot-deviation-principle-for-finite-perfect-information-games.md).

## Expansion

A proof must show that if some player gains by deviating after some finite history, then by continuity at infinity she also gains by a deviation that differs from her strategy at only finitely many stages; and that, among such deviations, a backward induction from the last stage at which the deviation differs yields a profitable deviation at a single stage after a single history. The converse direction is immediate.

## Sources

- Drew Fudenberg and Jean Tirole, *Game Theory*, MIT Press, 1991, Section 4.2 (the one-stage deviation principle for multistage games with observed actions that are continuous at infinity).
