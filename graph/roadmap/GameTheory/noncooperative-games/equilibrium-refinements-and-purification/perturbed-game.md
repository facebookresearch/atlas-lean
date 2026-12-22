# Perturbed game of an extensive game

Let $\Gamma$ be a finite extensive-form game with information sets in which every player has perfect recall, and write $C_h$ for the set of choices at an information set $h$. A perturbation $\eta$ of $\Gamma$ assigns to every choice $c\in C_h$ at every information set $h$ of a player (not of chance) a number $\eta(c)\gt 0$, such that $\sum_{c\in C_h}\eta(c)\lt 1$ for every such $h$. In the perturbed game $(\Gamma,\eta)$ a behavior strategy $b_i$ of player $i$ is admissible if $b_i(c\mid h)\ge\eta(c)$ for every information set $h$ of $i$ and every $c\in C_h$; in particular it is completely mixed.

A profile $b$ of admissible behavior strategies is an equilibrium of $(\Gamma,\eta)$ if, for every player $i$, $\pi_i(b)\ge\pi_i(b_i',b_{-i})$ for every admissible behavior strategy $b_i'$ of $i$, where $\pi_i$ is the expected payoff of player $i$ in $\Gamma$.

## Depends on

- [Finite extensive-form game with information sets](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)

## Sources

- Reinhard Selten, "Reexamination of the perfectness concept for equilibrium points in extensive games", *International Journal of Game Theory* 4(1):25–55, 1975, [doi:10.1007/bf01766400](https://doi.org/10.1007/bf01766400), Section 7, pp. 36–37 (minimum probabilities, condition (13), and equilibrium points of perturbed games).
