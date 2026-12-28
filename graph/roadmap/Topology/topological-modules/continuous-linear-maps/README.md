# Continuous linear maps

Let $\sigma:R\to S$ be a semiring homomorphism and let $M,N$ be modules over $R,S$ respectively. Their underlying additive structures are commutative monoids, and both carry topologies. A continuous $\sigma$-semilinear map $f:M\to N$ is continuous, preserves zero and addition, and satisfies $f(rx)=\sigma(r)f(x)$. For the identity homomorphism this gives the usual continuous linear maps. No topology on the scalar semirings is required.

## Idea

Continuity tests the given topologies, not an extra property of the scalar homomorphism. For example, the same linear function can be continuous for one topology on its domain and discontinuous for a coarser one.

## Statements

- [Continuous semilinear maps (`ContinuousLinearMap`)](continuous-semilinear-maps.md)

## In Mathlib

- [Extension to a complete separated target along a dense uniformly inducing linear map, with zero as the fallback](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Extend.lean#L29 "ContinuousLinearMap.extend")
- [Restriction of the domain to a submodule with its subspace topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Restrict.lean#L95 "ContinuousLinearMap.domRestrict")
- [Viewing a continuous linear map over compatible restricted scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/RestrictScalars.lean#L38 "ContinuousLinearMap.restrictScalars")
- [A local test for a topological embedding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/EmbeddingOfLocal.lean#L157 "LinearMap.isEmbedding_of_restrict_nhds_zero"): let $E$ and $F$ be topological vector spaces over nontrivially normed fields $k$ and $l$, respectively. For an isometric ring homomorphism $\sigma:k\to l$, a $\sigma$-semilinear map $E\to F$ is a topological embedding if its restriction to some neighbourhood of zero is a topological embedding.
