# Objective descriptions in the two-player counter-machine reduction

The two-player construction starts with perfect observation and unrestricted recall. One player simulates a deterministic two-counter machine after the initial penny choices. The objectives distinguish legal halting simulations from paths that take an illegal decrement or zero-test branch. These are conditions on prefixes of unbounded length, not LTL descriptions of a finite monitor.

An expansion should specify finite input descriptions for the two objectives, their interpretation on complete plays, and the map from a machine and its initial counters to the game with its initial configuration. Verify the prefix tests against the machine instructions and the two directions relating halting to equilibrium existence. The role of the opening penny choices is to leave the players with opposing objectives if there is no legal halting simulation.

## Depends on

- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)
- [Matching pennies](../../../../GameTheory/noncooperative-games/nash-s-theorem/matching-pennies.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Matching pennies has no pure Nash equilibrium](../../../../GameTheory/noncooperative-games/nash-s-theorem/matching-pennies-has-no-pure-nash-equilibrium.md)

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §4.1, Theorem 26, Figs. 3–4 and the counter tests on pp. 251–252.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, §3, Theorem 11.
