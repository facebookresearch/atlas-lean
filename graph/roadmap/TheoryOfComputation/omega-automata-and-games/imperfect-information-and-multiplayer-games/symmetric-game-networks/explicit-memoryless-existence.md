# The memoryless equilibrium problem with explicit observations

The input consists of the finite local arena, a symmetric representation, an initial configuration, one LTL objective per player, required winners and losers, and an explicit table for each observation relation on pairs of global configurations. The candidate is a symmetric pure profile whose actions depend only on current information sets. A profitable unilateral deviation may use the player's entire observation history.

Bouyer, Markey and Vester state PSPACE-completeness for this constrained existence problem in Theorem 28. The proof task is to establish the upper bound with realizable deviations for the explicit tables, counting those tables in the input length.

## Proof sketch

The authors guess one realizable memoryless policy, transport it to all players, and check the winner and loser constraints. For each loser the search fixes the other players’ policies: it needs a satisfying path induced by a legal observation-based strategy of the loser. The search is described on the fly; its realizability requirement is the separate proof obligation below. For the lower bound the authors cite the PSPACE-hardness proof for LTL model checking.

## Depends on

- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Polynomial space for decision problems](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reducibility](../../../complexity-classes/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Proof depends on

- [Realizable unilateral deviations in the equilibrium test](realizable-unilateral-deviations.md)
- [A symmetric strategy profile is determined by one player’s policy](one-player-policy.md)
- [Satisfiability, validity and model checking of LTL are PSPACE-complete](../../../completeness-other-classes/satisfiability-and-model-checking-for-linear-tem/ltl-pspace-complete.md)

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §4.3, Theorem 28 (explicit input), and the discussion preceding it.
