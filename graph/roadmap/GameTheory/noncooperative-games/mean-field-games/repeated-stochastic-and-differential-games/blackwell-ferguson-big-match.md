# Blackwell-Ferguson value of the Big Match

The Big Match is an undiscounted absorbing game whose limiting-average value is one half, yet the maximizer can approach it only with history-dependent strategies, since stationary and Markov strategies guarantee nothing.

**Setting.** The absorbing [stochastic game](stochastic-game.md) with one non-absorbing state where player 1 chooses $T$ or $B$ and player 2 chooses $L$ or $R$. Stage payoffs to player 1 are $r(T,L)=1$, $r(T,R)=0$, $r(B,L)=0$, $r(B,R)=1$; after $T$ is played the play is absorbed and the stage payoff obtained at that stage is repeated forever, while $B$ leaves the state unchanged. Write $r_t$ for the stage payoff at stage $t$.

**Theorem (Blackwell-Ferguson 1968).** The limiting-average game has value $\tfrac12$:

$$
\sup_{\sigma}\inf_{\tau}\mathbb{E}_{\sigma,\tau}\Big[\liminf_{n\to\infty}\frac{1}{n}\sum_{t=1}^{n}r_t\Big]=\inf_{\tau}\sup_{\sigma}\mathbb{E}_{\sigma,\tau}\Big[\limsup_{n\to\infty}\frac{1}{n}\sum_{t=1}^{n}r_t\Big]=\frac{1}{2}.
$$

Player 2 guarantees $\tfrac12$ by playing $L$ and $R$ with probability $\tfrac12$ each, independently at every stage. For every $\varepsilon>0$ player 1 has a history-dependent strategy, depending on past counts of player 2's actions, guaranteeing $\tfrac12-\varepsilon$, whereas no stationary or Markov strategy of player 1 guarantees more than $0$.

## Depends on

- [Stochastic game](stochastic-game.md)

## Proof depends on

None.

## Expansion

- Player 2's i.i.d. fair mixing yields expected payoff exactly $\tfrac12$ at every stage whether or not absorption occurs.
- Against a Markov strategy with absorption probabilities $x_t$, player 2 plays $R$ forever if $\sum_tx_t=\infty$, and otherwise $R$ until the tail sum is below $\varepsilon$ and then $L$, holding the payoff to at most $\varepsilon$.
- Player 1's strategy plays $T$ with a small probability decreasing in the running excess of $R$ over $L$; a random-walk estimate shows the payoff is at least $\tfrac12-\varepsilon$.

## Sources

- Blackwell, D., and Ferguson, T. S. (1968). The big match. Annals of Mathematical Statistics 39, 159-163. [doi:10.1214/aoms/1177698513](https://doi.org/10.1214/aoms/1177698513)
