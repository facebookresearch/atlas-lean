# Rubinstein's alternating-offers bargaining theorem

In the [alternating-offers bargaining game](alternating-offers-bargaining-game.md) with discount factors $\delta_1,\delta_2\in(0,1)$, set

$$
x^*=\frac{1-\delta_2}{1-\delta_1\delta_2},\qquad y^*=\frac{1-\delta_1}{1-\delta_1\delta_2}.
$$

The game has a unique subgame-perfect equilibrium. In it, player 1 always proposes the partition $(x^*,1-x^*)$ and accepts a proposal exactly when it gives her at least $1-y^*=\delta_1x^*$, and player 2 always proposes the partition $(1-y^*,y^*)$ and accepts a proposal exactly when it gives her at least $1-x^*=\delta_2y^*$. Agreement is reached immediately on $(x^*,1-x^*)$.

## Depends on

- [Alternating-offers bargaining game](alternating-offers-bargaining-game.md)

## Proof depends on

- [One-shot deviation principle for multistage games continuous at infinity](../extensive-form-repeated-and-bayesian-games/backward-induction-and-subgame-perfection/one-shot-deviation-multistage-continuous-at-infinity.md)

## Expansion

A proof must check by the one-shot deviation principle that the stated strategies form a subgame-perfect equilibrium, and prove uniqueness by bounding the supremum and infimum of each player's subgame-perfect payoffs in the subgames where she proposes: a responder accepts any share exceeding her discounted best continuation payoff and rejects any share below her discounted worst one, which yields inequalities forcing the supremum and infimum to coincide with $x^*$ for player 1 and $y^*$ for player 2, and which rule out delay.

## Sources

- Ariel Rubinstein, "Perfect Equilibrium in a Bargaining Model", *Econometrica* 50(1):97–109, 1982, [doi:10.2307/1912531](https://doi.org/10.2307/1912531).
