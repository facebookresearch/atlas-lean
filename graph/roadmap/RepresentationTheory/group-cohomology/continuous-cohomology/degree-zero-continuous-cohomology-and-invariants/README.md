# Degree-zero continuous cohomology and invariants

Let $G$ be a topological group and $k$ a ring equipped with a topology. For a continuous representation $A$ of $G$ over $k$, the degree-zero continuous cohomology of $G$ with coefficients in $A$ is isomorphic, as a topological $k$-module, to the submodule of vectors fixed by every element of $G$.

## Idea

A degree-zero cocycle has no independent group arguments: evaluation identifies its data with one vector. The condition surviving in degree zero is invariance under the action.

## Statements

- [The degree-zero cohomology isomorphism](the-degree-zero-cohomology-isomorphism.md) — `ContinuousCohomology.zeroIso`.

## In Mathlib

- [`Mathlib/RepresentationTheory/Homological/ContCohomology/Basic`: the homogeneous cochain complex defining the cohomology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/ContCohomology/Basic.lean#L112 "TopRep.homogeneousCochains")
- [`Mathlib/RepresentationTheory/Homological/ContCohomology/Functoriality`: the induced maps for change of group and coefficients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/ContCohomology/Functoriality.lean#L148 "ContinuousCohomology.map")
