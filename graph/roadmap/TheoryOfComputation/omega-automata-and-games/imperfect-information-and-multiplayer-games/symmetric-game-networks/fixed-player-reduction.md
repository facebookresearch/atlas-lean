# The fixed-player LTL reduction to symmetric game networks

Fix $n\geq3$. The instance is a finite symmetric $n$-player game network, its representation, an initial configuration and one LTL objective per player. The finite local action and transition tables and the observation equivalences on configurations can be listed explicitly. Atoms test local states of specified players. Objectives must respect observations; pure strategies have access to the whole observation history.

The fixed-player target of Theorem 27 is undecidability of symmetric equilibrium existence from the initial configuration. The workshop formulation also asks about ordinary equilibrium existence without a symmetry constraint on the candidate profile. To expand the reduction, give the finite local arena and initial configuration that realize the two processes and the environment, the observation equivalences on the whole product, and the objectives. Check invariance of objectives on indistinguishable plays, the role permutations, both implications of the reduction, and the fixed player count, including the extra roles when $n>3$.

## Proof sketch

Bouyer, Markey and Vester start from distributed LTL synthesis against an adversarial environment. They add matching pennies so that the two processes can both win by enforcing the specification; if they cannot enforce it, the environment or one losing process can improve. Their fixed-player result concerns existence, not positive existence.

## Depends on

- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Distributed LTL synthesis for two processes with private inputs is undecidable](distributed-ltl-synthesis.md)
- [Matching pennies turns a distributed sure win into a pure equilibrium](matching-pennies-sure-win.md)
- [Ordinary equilibrium existence reduces to symmetric equilibrium existence](tagged-copies.md)

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §4.2, Theorem 27 (symmetric equilibrium) and the argument immediately before it.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, §3, Theorem 16 (ordinary and symmetric equilibrium).
