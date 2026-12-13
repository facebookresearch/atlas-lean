# Selten's trembling-hand perfect equilibrium existence theorem

Let $\Gamma$ be a finite extensive-form game with information sets in which every player has perfect recall.

1. **Existence.** $\Gamma$ has at least one perfect equilibrium.
2. **Subgame perfection.** Every perfect equilibrium of $\Gamma$ is a subgame perfect equilibrium of $\Gamma$.

## Depends on

- [Perfect equilibrium](perfect-equilibrium.md)
- [Subgame perfect equilibrium of a finite extensive game](subgame-perfect-equilibrium.md)
- [Finite extensive-form game with information sets](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)

## Proof depends on

- [Nash's theorem](../nash-s-theorem/exists-is-mixed-nash.md)

## Expansion

- Agent normal form: let each information set be played by a separate agent with the payoff of the player who owns it, and show that perfect equilibria of $\Gamma$ and of its agent normal form correspond.
- Existence: every perturbed agent normal form is a finite game with strategies restricted to a polytope of completely mixed strategies, so it has an equilibrium; the behavior strategy profiles form a compact set, so equilibria for a test sequence have a convergent subsequence.
- Subgame perfection: every equilibrium of a perturbed game reaches every node with positive probability, so it induces an equilibrium of every perturbed subgame; pass to the limit along the test sequence.

## Sources

- Reinhard Selten, "Reexamination of the perfectness concept for equilibrium points in extensive games", *International Journal of Game Theory* 4(1):25–55, 1975, [doi:10.1007/bf01766400](https://doi.org/10.1007/bf01766400): Theorem 6, Section 11, p. 48 (item 1, via Theorems 4 and 5 on the agent normal form); Theorem 2 and its Corollary, Section 8, p. 39 (item 2).
