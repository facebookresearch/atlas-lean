# Uniform structures on topological groups

For a group $G$ with a uniform structure, the uniform group condition is that $(x,y)\mapsto xy^{-1}$ be uniformly continuous from $G\times G$, with its product uniformity, to $G$.

## Idea

Division measures the discrepancy between two group elements. In a uniform group a Cauchy filter can therefore be tested by asking whether the discrepancies between its late values approach the identity.

## Statements

- [Uniform continuity of division (`IsUniformGroup`)](uniform-continuity-of-division.md)

## In Mathlib

- [A proper filter is Cauchy exactly when pairwise quotients tend to the identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/IsUniformGroup/Basic.lean#L60 "IsUniformGroup.cauchy_iff_tendsto")
- [Pulling back a uniform group structure along a homomorphism gives a uniform group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/IsUniformGroup/Constructions.lean#L58 "IsUniformGroup.comap")
