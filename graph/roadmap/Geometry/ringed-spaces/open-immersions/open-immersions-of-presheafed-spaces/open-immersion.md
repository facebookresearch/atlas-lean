# An open immersion of presheafed spaces

Let $C$ be any category. A morphism $f:(X,F)\to(Y,G)$ of $C$-valued presheafed spaces is an open immersion precisely when its continuous map is a homeomorphism onto an open subspace of $Y$ and, for every open $U\subseteq X$, the section map $G(f(U))\to F(f^{-1}(f(U)))$ is an isomorphism in $C$. Here $f^{-1}(f(U))=U$ because the map on points is injective.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.IsOpenImmersion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/OpenImmersion.lean#L70 "AlgebraicGeometry.PresheafedSpace.IsOpenImmersion").
