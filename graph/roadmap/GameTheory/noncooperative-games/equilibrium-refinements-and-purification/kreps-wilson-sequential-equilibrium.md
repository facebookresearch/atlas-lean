# Kreps–Wilson sequential equilibrium existence theorem

Let $\Gamma$ be a finite extensive-form game with information sets in which every player has perfect recall and every move of chance has positive probability.

1. **Existence.** $\Gamma$ has at least one sequential equilibrium.
2. **Perfect equilibria are sequential.** If $b$ is a perfect equilibrium of $\Gamma$, then there is a system of beliefs $\mu$ such that $(b,\mu)$ is a sequential equilibrium.
3. **Sequential equilibria are subgame perfect.** If $(b,\mu)$ is a sequential equilibrium, then $b$ is a subgame perfect equilibrium of $\Gamma$.
4. **Generic finiteness of outcomes.** Fix the game tree, the information sets and the chance probabilities, and regard the payoffs as a vector $u\in\mathbb{R}^{N\times Z}$, where $Z$ is the set of terminal nodes. Let $F$ be the set of $u$ for which the set of probability distributions on $Z$ induced by the sequential equilibria of the resulting game is infinite. Then the closure of $F$ has Lebesgue measure zero.

## Depends on

- [Sequential equilibrium](sequential-equilibrium.md)
- [Perfect equilibrium](perfect-equilibrium.md)
- [Subgame perfect equilibrium of a finite extensive game](subgame-perfect-equilibrium.md)
- [Finite extensive-form game with information sets](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Consistent assessment](consistent-assessment.md)

## Proof depends on

- [Selten's trembling-hand perfect equilibrium existence theorem](selten-trembling-hand-perfect-equilibrium.md)

## Expansion

- Perfect implies sequential: take the completely mixed equilibria $b^k$ of perturbed games converging to $b$, pass to a subsequence along which the Bayes beliefs converge, and use optimality in the perturbed games together with perfect recall to obtain sequential rationality of the limit assessment.
- Existence then follows from the existence of perfect equilibria.
- Subgame perfection: consistency forces beliefs inside a subgame to be limits of the Bayes beliefs of the fully mixed sequence restricted to the subgame, hence to follow Bayes' rule at the information sets that the subgame's own strategies reach, so sequential rationality yields a Nash equilibrium of every subgame.
- Generic finiteness: describe the set of pairs of payoffs and equilibrium outcome distributions as a semialgebraic set, and use a dimension count with Sard's theorem to show that its projection to payoffs has finite fibers off a closed null set.

## Sources

- David M. Kreps and Robert Wilson, "Sequential Equilibria", *Econometrica* 50(4):863–894, 1982, [doi:10.2307/1912767](https://doi.org/10.2307/1912767): Section 6, Proposition 1, p. 876 (item 1); Section 7, Proposition 5, p. 882 (item 2); Section 6, Proposition 3, p. 876 (item 3); Section 6, Theorem 2, p. 881, with the definition of "generic" on p. 878 (item 4).
