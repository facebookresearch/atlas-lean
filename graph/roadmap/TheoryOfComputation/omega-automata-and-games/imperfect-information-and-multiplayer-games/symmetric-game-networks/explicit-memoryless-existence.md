# Constrained memoryless equilibrium existence with explicit observations is PSPACE-complete

The input is a finite symmetric game network, a symmetric representation, a starting configuration and LTL objectives. Each observation relation is given by its table on **pairs of global configurations**. Given sets of required winners and losers, deciding whether a symmetric pure equilibrium meets those constraints and uses only current information sets is PSPACE-complete. The input length here includes the observation tables; this is not complexity measured in the size of a succinct network template.

## Proof sketch

The proof guesses one realizable memoryless strategy for player $0$. It uses the representation to recover the others and checks the resulting outcome against the winner and loser constraints. For each loser it fixes all other policies and checks whether an alternative path satisfies that player's formula. The tables are large enough to store the guessed policy in polynomial space; paths are checked on the fly. The lower bound uses the PSPACE-hardness proof for LTL model checking.

## Depends on

- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Polynomial space for decision problems](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reducibility](../../../complexity-classes/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Proof depends on

- [A symmetric strategy profile is determined by one player’s policy](one-player-policy.md)
- [Satisfiability, validity and model checking of LTL are PSPACE-complete](../../../completeness-other-classes/satisfiability-and-model-checking-for-linear-tem/ltl-pspace-complete.md)

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §4.3, Theorem 28 (explicit input), and the discussion preceding it.
