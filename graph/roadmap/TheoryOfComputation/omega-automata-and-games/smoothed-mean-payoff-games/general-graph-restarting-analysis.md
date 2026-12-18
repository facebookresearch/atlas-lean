# Verifying the restarting analysis on general mean-payoff game graphs

Which estimates establish the claimed bounds for restarting policy iteration when different starting vertices may have different mean-payoff values? The target here is the argument for the game with perturbed **real** rewards, not a bit bound for an unperturbed integer input.

## Expansion

Follow Algorithm 3 and the proof of Corollary 17 in Asadi, Chatterjee and Luo. Specify the one-time reward perturbation from Definition 2, the discounted-policy calls, the candidate-pair optimality test, and the fallback that returns policies and values if the test never succeeds. Separate correctness of the returned pair from the cost of obtaining it.

Trace the two estimates separately. For the high-probability estimate (§8.2, Lemma 19), identify the iteration bound in Lemma 18 and the Blackwell-threshold tail used through Lemma 12. For the expectation (§8.3, Lemma 20), identify the deterministic cap and the expectation of the **truncated** inverse gap in Lemma 14. Account for the arithmetic cost of the calls, test and fallback as well as the number of iterations. A theorem page for either estimate needs a settling source for that estimate in the general-graph model.

## Depends on

- [Quantitative games and their values](../quantitative-games/quantitative-games-and-values.md)
- [Arenas and positional strategies](../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)

## Proof depends on

None.

## Sources

- Ali Asadi, Krishnendu Chatterjee and Ruichen Luo, [*Algorithms with Smoothed Polynomial-Time Complexity for Deterministic Discounted-sum and Mean-payoff Games*](https://arxiv.org/abs/2610.14150v1), arXiv:2610.14150v1, §§2–3, 7.1, 7.3–7.4 and 8, especially Algorithm 3, Lemmas 18–20, and the proof of Corollary 17. This is the preprint whose argument is to be checked.
