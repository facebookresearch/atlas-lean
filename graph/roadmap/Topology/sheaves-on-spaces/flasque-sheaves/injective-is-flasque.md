# An injective sheaf is flasque

Let $X$ be a topological space, an object of `TopCat.{u}`. Every injective object $F$ of the category of sheaves of abelian groups on $X$ (values in `AddCommGrpCat.{u}`) is flasque ([`TopCat.Sheaf.IsFlasque`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Flasque.lean#L68 "TopCat.Sheaf.IsFlasque")): for open sets $V \subseteq U$ the restriction $F(U) \to F(V)$ is surjective. The argument extends a morphism out of the sheaf representing sections over $V$ along the monomorphism into the sheaf representing sections over $U$ ([monomorphism of representing sheaves](rep-map-mono.md)).

## Sources

- [`MathlibExt.Topology.Sheaves.injective_isFlasque`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/FlasqueAcyclic.lean#L409).
