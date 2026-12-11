# Conditioning and discount selection in the ergodic proof

The proof for ergodic deterministic two-player mean-payoff games uses two different estimates. One concerns the random rewards; the other determines how close to one a discount factor must be before discounted policy iteration identifies a mean-payoff optimal pair.

## Expansion

Separate the following steps of Loff and Skomra's argument:

- Specify the generic set of reward vectors with a unique pair of bias-induced policies (Proposition 3). A bias is a vector solving the ergodic optimality equations with the common game value; a bias-induced policy takes an edge attaining the optimum in those equations. Define the condition number on that generic set as in Definition 4 and record its probability tail from Theorem 8.
- State Theorem 9 with its strict discount inequality and its hypothesis that the reward vector lies in the region of the specified policy pair. This is the step relating the same condition number to optimal policies for the discounted game.
- Record the discounted two-player policy-iteration bound used after Theorem 9, with its dependence on the discount factor. The proof combines it with both estimates; a bound for a one-player decision process alone is not the cited two-player result.

## Depends on

- [Ergodic mean-payoff game graphs](ergodic-game-graphs.md)
- [Independent edge rewards in the ergodic smoothed model](independent-edge-rewards.md)

## Proof depends on

None.

## Sources

- Bruno Loff and Mateusz Skomra, [*Smoothed Analysis of Deterministic Discounted and Mean-Payoff Games*](https://doi.org/10.4230/LIPIcs.ICALP.2024.147), ICALP 2024, §2, pp. 147:9–147:11, especially the ergodic equations, Proposition 3, Definition 4, Theorems 8–10 and footnote 11. The paragraph before Theorem 10 cites Ye and Hansen, Miltersen and Zwick for discounted policy iteration.
