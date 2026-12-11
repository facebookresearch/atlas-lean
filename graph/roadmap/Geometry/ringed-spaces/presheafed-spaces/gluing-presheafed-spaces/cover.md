# The pieces cover the glued space

Let $C$ be a category with all small limits. Given [gluing data](gluing-data.md) for a small family of $C$-valued presheafed spaces $U_i$, let $X$ be their glued space and $\iota_i:U_i\to X$ its canonical morphisms. For each point $x\in X$, there is an index $i$ and a point $y\in U_i$ whose image under the underlying continuous map of $\iota_i$ is $x$. The index may depend on $x$; no one piece is required to cover $X$.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.GlueData.ι_jointly_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/PresheafedSpace/Gluing.lean#L529 "AlgebraicGeometry.PresheafedSpace.GlueData.ι_jointly_surjective").
