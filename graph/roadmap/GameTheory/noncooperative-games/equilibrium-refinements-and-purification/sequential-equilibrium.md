# Sequential equilibrium

Let $\Gamma$ be a finite extensive-form game with information sets in which every player has perfect recall and every move of chance has positive probability, with terminal nodes $Z$ and payoffs $u_i(z)$. For a behavior strategy profile $b$ and a node $x$, write $P_b(z\mid x)$ for the probability that play starting at $x$ and following $b$ ends at the terminal node $z$. Given an assessment $(b,\mu)$, the conditional expected payoff of player $i$ at an information set $h$ of $i$ is

$$
\pi_i(b\mid h,\mu)=\sum_{x\in h}\mu(x\mid h)\sum_{z\in Z}P_b(z\mid x)u_i(z).
$$

The assessment $(b,\mu)$ is sequentially rational if $\pi_i(b\mid h,\mu)\ge\pi_i((b_i',b_{-i})\mid h,\mu)$ for every player $i$, every information set $h$ of $i$ and every behavior strategy $b_i'$ of $i$. It is a sequential equilibrium if it is consistent and sequentially rational.

## Depends on

- [Consistent assessment](consistent-assessment.md)
- [Behavior Strategy](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Finite extensive-form game with information sets](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)

## Sources

- David M. Kreps and Robert Wilson, "Sequential Equilibria", *Econometrica* 50(4):863–894, 1982, [doi:10.2307/1912767](https://doi.org/10.2307/1912767), Sections 4 and 5.
