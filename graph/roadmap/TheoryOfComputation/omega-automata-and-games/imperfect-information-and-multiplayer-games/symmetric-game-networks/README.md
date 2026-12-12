# Nash equilibria in symmetric game networks

Each player moves one copy of the same arena, but sees only an observation of the joint configuration. A symmetric equilibrium uses one policy in every role; a unilateral deviation need not use that policy. For example, in Bouyer, Markey and Vester’s six-player card tournament a player can see its own hand, count the cards held by its two neighbors, and see nothing at the other table.

Bouyer, Markey and Vester state fixed-population undecidability already at three players for LTL objectives and unrestricted recall. For constrained memoryless existence the journal reports PSPACE-completeness with explicit observation tables (Theorem 28) and EXPSPACE-completeness for its succinct input with a binary population (Theorem 33). A binary population supplied as input, an existential choice of population, and a single policy required to work at every size are three different questions.

## The local arena and its symmetries

- [Game networks with partial observation](game-network.md)
- [Symmetric representations of a game network](symmetric-representation.md)
- [Realizable symmetric strategy profiles](symmetric-profile.md)
- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)
- [A symmetric strategy profile is determined by one player’s policy](one-player-policy.md)

## Reductions between existence problems

- [Ordinary equilibrium existence reduces to symmetric equilibrium existence](tagged-copies.md)
- [The paired matching-pennies reduction for positive existence](positive-to-existence.md)

## A fixed number of players

- [Distributed LTL synthesis for two processes with private inputs is undecidable](distributed-ltl-synthesis.md)
- [Matching pennies turns a distributed sure win into a pure equilibrium](matching-pennies-sure-win.md)
- [The fixed-player LTL reduction to symmetric game networks](fixed-player-reduction.md)
- [Objective descriptions in the two-player counter-machine reduction](counter-machine-objectives.md)
- [Realizable unilateral deviations in the equilibrium test](realizable-unilateral-deviations.md)
- [The memoryless equilibrium problem with explicit observations](explicit-memoryless-existence.md)

## Succinct families and memory bounds

- [Succinct symmetric game networks](succinct-network.md)
- [Halting and positive symmetric equilibria on some tape ring](positive-tape-rings.md)
- [Parameterized equilibrium existence without the positivity constraint](parameterized-existence.md)
- [One policy for every population size](uniform-all-sizes.md)
- [Encoding the bounded-memory equilibrium problem for succinct networks](succinct-bounded-memory.md)

In [SR 2014](https://doi.org/10.4204/EPTCS.146.7), Bouyer, Markey and Vester’s Theorem 11 states undecidability of both unconstrained and constrained symmetric equilibrium existence for two players with perfect information and nonregular objectives. Their Theorem 12 states undecidability of both unconstrained and positive (all players winning) parameterized symmetric equilibrium existence for LTL objectives, even for memoryless strategies. The workshop text asks for one policy that works for every population size; the journal’s §5.1 asks for some size and a policy at that size.

The bounded-memory statement in the workshop paper (Theorem 14) covers existence with prescribed winners and losers, all players winning, and no payoff constraints. The journal distinguishes explicit observation tables (§4.3) from succinct networks (§5.2).

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, especially Example 9 and §§3–5.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, §§2–3 (Propositions 10 and 13 and Theorems 11, 12, 14 and 16).
