# Realizable unilateral deviations in the equilibrium test

Fix an initial configuration, a realizable pure candidate profile and a player $i$ who loses on its outcome. A profitable deviation must be a **single legal strategy** for $i$ whose outcome against the other, unchanged strategies satisfies $i$'s objective. It chooses the same action on any two observation-equivalent histories and a legal action at every history, including those off the proposed outcome. A memory bound on the candidate does not restrict the deviator to that bound.

The one-player search used in the complexity argument must therefore test existence of a path **induced by such a strategy**, not just existence of an arena path satisfying the LTL objective. An expansion should specify the paths recognized by the test and verify both directions: every profitable realizable deviation yields an accepted path, and an accepted path has a legal, observation-based strategy witness. Account for histories that are indistinguishable to $i$ when the available actions at their last local states differ, and for the space used by the test.

## Depends on

- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)

## Proof depends on

None.

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, Definition 1 and the strategy convention in §2.1, Definition 6 and realizability in §2.2.1, and the deviation tests in §§4.3 and 5.2.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, §3, the one-player deviation automaton following Theorem 14.
