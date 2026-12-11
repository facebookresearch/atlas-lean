# Cotangent dimension zero characterizes fields

Let $R$ be a commutative Noetherian local ring with identity, with $1\ne0$. Write $\mathfrak m$ for its unique maximal ideal and $k=R/\mathfrak m$ for its residue field. The cotangent space $\mathfrak m/\mathfrak m^2$ is a vector space over $k$.

$$\dim_k(\mathfrak m/\mathfrak m^2)=0\quad\Longleftrightarrow\quad R\text{ is a field}.$$

The field condition is on $R$ itself: every nonzero element of $R$ is a unit.

## Related results

- [The conormal module as an ideal modulo its square](https://github.com/facebookresearch/atlas-lean/blob/0e99eef1819689076f374bacf3f1c1d5b72aeaf7/graph/roadmap/RingTheory/algebras-and-differentials/conormal-module-of-an-ideal/ideal-modulo-its-square.md)
- [Conormal modules under a surjective ring map](https://github.com/facebookresearch/atlas-lean/blob/8a6b6c977f55c4e544fbdb843b54c57928947edd/graph/roadmap/RingTheory/algebras-and-differentials/conormal-module-of-an-ideal/conormal-modules-under-a-surjective-ring-map/README.md)
- [The minimum number of generators over a local ring](../../modules/nakayama-and-finite-modules/generator-number.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalRing.finrank_cotangentSpace_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L386 "IsLocalRing.finrank_cotangentSpace_eq_zero_iff").
