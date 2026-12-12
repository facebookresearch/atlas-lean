# An open immersion identifies its source with a restriction

Let $C$ be a category and let $f:(X,F)\to(Y,G)$ be an open immersion of $C$-valued presheafed spaces. There is a canonical isomorphism from $(X,F)$ to the restriction of $(Y,G)$ along the underlying open embedding $X\to Y$. On the space $X$ it is the identity; on each open $U\subseteq X$ its section map is the isomorphism from $G(f(U))$ to $F(U)$ supplied by $f$.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isoRestrict`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/OpenImmersion.lean#L113 "AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isoRestrict").
