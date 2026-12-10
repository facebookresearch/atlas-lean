# Lower and upper values of a stochastic parity game

In a [turn-based stochastic parity game](stochastic-parity-game.md), a strategy for Player $i$ chooses a legal successor at every finite history ending at a nonterminal state of Player $i$. The choice is deterministic and may depend on the entire history. At terminal states there is no choice. From any start $s$, a pair $(\sigma_1,\sigma_2)$ of strategies induces a probability measure $\mathbb{P}^s_{\sigma_1,\sigma_2}$ on completed paths: a cylinder of a history starting at $s$ and consistent with both strategies has probability the product of its Nature-step probabilities (the empty product is $1$), and every other cylinder has probability $0$. Once the strategies are fixed, the tree of histories starting at $s$ is countably branching and has countably many nodes, even if the arena itself is uncountable.

Writing $J_s(\sigma_1,\sigma_2)=\int\Phi\,d\mathbb{P}^s_{\sigma_1,\sigma_2}$ for the expected payoff to Player 1, define the lower and upper values by

$$
\mathrm{Val}_{\downarrow}(s)=\sup_{\sigma_1}\inf_{\sigma_2} J_s(\sigma_1,\sigma_2),\qquad
\mathrm{Val}_{\uparrow}(s)=\inf_{\sigma_2}\sup_{\sigma_1} J_s(\sigma_1,\sigma_2).
$$

The game is determined at $s$ if these two numbers coincide.

## Depends on

- [Turn-based stochastic parity game](stochastic-parity-game.md)

## Sources

- M. Mio, “On the equivalence of game and denotational semantics for the probabilistic μ-calculus”, *Logical Methods in Computer Science* 8(2:07) (2012), doi:[10.2168/LMCS-8(2:7)2012](https://doi.org/10.2168/LMCS-8(2:7)2012), §4, Definitions 4.4–4.13, pp. 7–9 (trees, strategy-induced measures, expectation, values and determinacy).
