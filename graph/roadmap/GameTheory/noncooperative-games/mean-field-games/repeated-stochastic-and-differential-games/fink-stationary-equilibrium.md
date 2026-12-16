# Fink-Takahashi stationary equilibria of discounted stochastic games

Every finite discounted stochastic game with any number of players has a Nash equilibrium in stationary strategies, which is an equilibrium from every initial state and hence subgame perfect.

**Setting.** An $n$-player [stochastic game](stochastic-game.md) with $n\ge 1$, finite state space $S$, finite action sets $A^i(s)$, payoffs $r^i$, transition $q$ and discount rate $\lambda\in(0,1]$, evaluated by $\gamma^i_\lambda$.

**Theorem (Fink 1964; Takahashi 1964).** There is a stationary profile $x=(x^i)_{i}$, $x^i(s)\in\Delta(A^i(s))$, such that for every initial state $s_1$, every player $i$ and every behavior strategy $\sigma^i$,

$$
\gamma^i_\lambda(s_1,\sigma^i,x^{-i})\le\gamma^i_\lambda(s_1,x).
$$

## Depends on

- [Stochastic game](stochastic-game.md)

## Proof depends on

None.

## Sources

- Fink, A. M. (1964). Equilibrium in a stochastic n-person game. Journal of Science of the Hiroshima University, Series A-I 28, 89-93. [doi:10.32917/hmj/1206139508](https://doi.org/10.32917/hmj/1206139508)
- Takahashi, M. (1964). Equilibrium points of stochastic non-cooperative n-person games. Journal of Science of the Hiroshima University, Series A-I 28, 95-99. [doi:10.32917/hmj/1206139509](https://doi.org/10.32917/hmj/1206139509)
