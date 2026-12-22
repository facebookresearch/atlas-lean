# Operator neighbourhoods for uniform convergence on a family

Let $E,F$ be vector spaces over normed fields $k,l$, with topologies on $E,F$ making $F$ an additive topological group. Fix a ring homomorphism $\sigma:k\to l$. Give the continuous $\sigma$-semilinear maps $E\to F$ the topology of uniform convergence on a nonempty family $\mathcal S$ of subsets of $E$ directed by inclusion. A basis of neighbourhoods of the zero map consists of all sets of maps carrying $S$ into $V$, where $S\in\mathcal S$ and $V$ is a neighbourhood of zero in $F$.

## Idea

A neighbourhood tests the error of an operator on a specified part of its domain. Directedness lets one cover finitely many test sets by a single larger one. The choice of test family distinguishes compact, bounded and pointwise convergence.

## Statements

- [Testing an operator on one set at a time (`UniformConvergenceCLM.hasBasis_nhds_zero`)](testing-an-operator-on-one-set-at-a-time.md)

## In Mathlib

- [The compact-convergence choice of test family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Spaces/CompactConvergenceCLM.lean#L54 "CompactConvergenceCLM")
- [Testing operators on von Neumann bounded sets in the strong topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean#L108 "ContinuousLinearMap.hasBasis_nhds_zero")
- [Pointwise convergence detected by evaluation at each vector](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Spaces/PointwiseConvergenceCLM.lean#L102 "PointwiseConvergenceCLM.tendsto_iff_forall_tendsto")
- [Bounded images on the test sets as a criterion for continuous scalar multiplication on a submodule of functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/UniformConvergence.lean#L117 "UniformOnFun.continuousSMul_submodule_of_image_bounded")
