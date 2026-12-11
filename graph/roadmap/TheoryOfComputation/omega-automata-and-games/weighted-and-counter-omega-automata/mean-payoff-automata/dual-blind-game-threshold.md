# The dual threshold problem for blind mean-payoff games

Fix either the lower or the upper mean-payoff convention. Given a finite blind game with integer transition weights and a rational threshold $\nu$, it is undecidable whether

$$
\forall\sigma,\quad \sup_\tau P(\sigma,\tau)\geq\nu.
$$

Here $\sigma$ ranges over the pure blind strategies of the player choosing actions, $\tau$ ranges over the responses of the player choosing successor states, and $P(\sigma,\tau)$ is the mean payoff of their play. The two-counter reduction uses threshold zero.

## Proof sketch

Chatterjee and coauthors use the dual of the strict infimum test in the blind-game reduction. Reversing the sign of the weights exchanges lower and upper mean payoff; the strict comparison on the infimum becomes a non-strict comparison on the supremum in the dual decision problem.

## Depends on

- [Blind mean-payoff games](blind-mean-payoff-games.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A positive worst-case payoff in a blind game is undecidable](positive-blind-game-payoff.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §5, Theorem 5; [full version](https://arxiv.org/abs/1006.1492v1), Appendix B, proof of Theorem 5 (the two blind-game tests).
- A. Degorre, L. Doyen, R. Gentilini, J.-F. Raskin and S. Toruńczyk, [“Energy and Mean-Payoff Games with Imperfect Information”](https://doi.org/10.1007/978-3-642-15205-4_22), CSL 2010, §2 (duality of the two mean payoffs) and §4, Theorem 4 (strict threshold zero).
