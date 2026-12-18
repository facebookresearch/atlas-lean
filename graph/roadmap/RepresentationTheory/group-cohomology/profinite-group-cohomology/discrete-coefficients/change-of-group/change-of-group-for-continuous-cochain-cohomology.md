# Change of the group for continuous cochain cohomology

This node is still to be broken down. It covers inflation, restriction and corestriction for the
[continuous cohomology](../../continuous-cochain-cohomology/continuous-cohomology.md) $H^n_{\mathrm{cts}}(G, A)$ of a
profinite group $G$ with coefficients in a topological $G$-module $A$, defined on continuous cochains by the formulas
used for discrete modules, and their properties, which are the same as for discrete coefficients.

## Expansion

- Prove that, for an open [subgroup](../../../../../GroupTheory/group-basics/subgroup.md) $U$ of $G$, corestriction $H^n_{\mathrm{cts}}(U,A)\to H^n_{\mathrm{cts}}(G,A)$, given by the cochain formula of [The cochain formula for corestriction](cochain-formula-for-corestriction.md), satisfies $\operatorname{cor}\circ\operatorname{res}=(G:U)$ (stated without proof in Neukirch, Schmidt and Wingberg, 2020, Chapter II, §7, p. 138).
- Prove that [inflation and restriction on continuous cohomology](../../../../not-yet-classified/inflation-restriction-conjugation.md), and corestriction, commute with the connecting homomorphisms of the [long exact sequence for continuous cohomology](../../continuous-cochain-cohomology/long-exact-sequence-for-continuous-cohomology.md) (stated without proof in Neukirch, Schmidt and Wingberg, 2020, Chapter II, §7, p. 138).
- Prove that, when $A$ is discrete, inflation, restriction and corestriction agree with [the maps for discrete coefficients](inflation-restriction-and-conjugation.md) (stated without proof in Neukirch, Schmidt and Wingberg, 2020, Chapter II, §7, p. 138).

## Depends on

- [Continuous cohomology](../../continuous-cochain-cohomology/continuous-cohomology.md), for $H^n_{\mathrm{cts}}$
- [Inflation, restriction and conjugation](../../../../not-yet-classified/inflation-restriction-conjugation.md)
- [Subgroup](../../../../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

None.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter II, §7, p. 138:

  > The maps $\inf$, $\operatorname{res}$, $\operatorname{cor}$ with respect to a change of groups are defined and have
  > the same properties as the maps introduced in I §5. (Note that we exclusively made calculations there on the
  > chain level!)
