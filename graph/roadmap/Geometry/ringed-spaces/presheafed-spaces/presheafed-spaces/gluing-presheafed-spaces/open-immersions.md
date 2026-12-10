# Each piece maps by an open immersion

Let $C$ have all small limits, and let a small family of $C$-valued presheafed spaces $U_i$ be equipped with [gluing data](gluing-data.md). Let $X$ denote the colimit identifying the two maps from each overlap to its pieces. For every index $i$, the canonical morphism $\iota_i:U_i\to X$ is an open immersion. Its continuous map identifies $U_i$ homeomorphically with an open subspace of $X$, and for every open $W\subseteq U_i$, the induced map from the presheaf of $X$ on $\iota_i(W)$ to the presheaf of $U_i$ on $W$ is an isomorphism in $C$.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.GlueData.ιIsOpenImmersion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/PresheafedSpace/Gluing.lean#L487 "AlgebraicGeometry.PresheafedSpace.GlueData.ιIsOpenImmersion").
