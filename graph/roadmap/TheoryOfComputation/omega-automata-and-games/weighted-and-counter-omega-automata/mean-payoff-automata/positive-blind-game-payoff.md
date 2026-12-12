# A positive worst-case payoff in a blind game is undecidable

Fix either the lower or the upper mean payoff (the limit inferior or limit superior of the prefix averages). Given a finite blind game with integer transition weights, there is no algorithm to decide whether the first player has a pure blind strategy $\sigma$ such that

$$
\inf_\tau P(\sigma,\tau)>0,
$$

where $\tau$ ranges over all responses of the fully informed second player and $P$ is the payoff of the resulting play.

## Proof sketch

Degorre, Doyen, Gentilini, Raskin and Toruńczyk encode a deterministic two-counter machine in a blind game. If the machine halts, the first player repeats the accepting instruction sequence separated by a marker. In their construction the checks of successive instructions and separators then give payoff one, and the counter checks have a positive lower bound depending only on that finite sequence. If the machine does not halt, for each proposed action word the second player can select a check that gives a nonpositive payoff. The positive bound in the halting case is uniform over responses to that strategy.

## Depends on

- [Blind mean-payoff games](blind-mean-payoff-games.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- A. Degorre, L. Doyen, R. Gentilini, J.-F. Raskin and S. Toruńczyk, [“Energy and Mean-Payoff Games with Imperfect Information”](https://doi.org/10.1007/978-3-642-15205-4_22), CSL 2010, §4, Theorem 4 and its proof, using the gadgets of §3.
- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, [full version](https://arxiv.org/abs/1006.1492v1), Appendix B, proof of Theorem 5 (the strict infimum formulation).
