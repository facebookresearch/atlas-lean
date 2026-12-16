# Solan's equilibria in three-player absorbing games

Every three-player absorbing game with finitely many actions has an undiscounted epsilon-equilibrium for every epsilon, extending equilibrium existence beyond two players for this class of stochastic games.

**Setting.** A three-player absorbing [stochastic game](stochastic-game.md): one non-absorbing state, all other states absorbing with fixed payoff vectors, finite action sets. Uniform $\varepsilon$-equilibrium is defined as for two players: a profile $\sigma$ and $N\ge 1$ such that for all $n\ge N$, every player $i$ and every strategy $\tau^i$,

$$
\gamma^i_n(\tau^i,\sigma^{-i})\le\gamma^i_n(\sigma)+\varepsilon.
$$

**Theorem (Solan 1999).** For every $\varepsilon>0$ every three-player absorbing game with finitely many actions has a uniform $\varepsilon$-equilibrium.

## Depends on

- [Stochastic game](stochastic-game.md)

## Proof depends on

- [Fink-Takahashi stationary equilibria of discounted stochastic games](fink-stationary-equilibrium.md)

## Expansion

- Take stationary equilibria of discounted games with vanishing discount rate and suitably perturbed strategies, and pass to limits of strategies and payoffs.
- Classify the limit by whether it is absorbing, and in the non-absorbing case construct cyclic perturbations along which absorption occurs with controlled probabilities.
- Deviations are deterred by statistical monitoring and punishment at min-max levels of the deviator.

## Sources

- Solan, E. (1999). Three-player absorbing games. Mathematics of Operations Research 24, 669-698. [doi:10.1287/moor.24.3.669](https://doi.org/10.1287/moor.24.3.669)
