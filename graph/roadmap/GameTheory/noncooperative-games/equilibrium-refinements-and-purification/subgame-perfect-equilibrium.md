# Subgame perfect equilibrium of a finite extensive game

Let $\Gamma$ be a finite extensive-form game with information sets, and let $b=(b_1,\dots,b_n)$ be a profile of behavior strategies, with expected payoffs $\pi_i(b)$. A node $x$ is the root of a subgame if $x$ is the root of $\Gamma$, or if $x$ is a terminal node, a chance node or a decision node whose information set is $\lbrace x\rbrace$ and every information set of $\Gamma$ either consists of nodes of the subtree rooted at $x$ or contains no node of that subtree. The subgame is the game on that subtree with the inherited players, chance probabilities, information sets, choices and payoffs; $\Gamma$ itself is the subgame rooted at the root. A profile $b$ induces a profile on every subgame by restriction to the information sets of the subgame.

The profile $b$ is a Nash equilibrium of $\Gamma$ in behavior strategies if $\pi_i(b)\ge\pi_i(b_i',b_{-i})$ for every player $i$ and every behavior strategy $b_i'$ of $i$. It is a subgame perfect equilibrium of $\Gamma$ if the profile it induces on every subgame of $\Gamma$ is a Nash equilibrium of that subgame in behavior strategies.

## Depends on

- [Finite extensive-form game with information sets](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Behavior Strategy](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)

## Sources

- Reinhard Selten, "Reexamination of the perfectness concept for equilibrium points in extensive games", *International Journal of Game Theory* 4(1):25–55, 1975, [doi:10.1007/bf01766400](https://doi.org/10.1007/bf01766400), Section 5.
