# Pulling back a section commutes with taking its germ

Let $C$ have all small colimits and let $f:(X,F)\to(Y,G)$ be a morphism of $C$-valued presheafed spaces. The underlying point sets lie in the universe of the hom-sets of $C$; ‘small’ refers to that universe. Take an open $V\subseteq Y$ and a point $x\in X$ with $f(x)\in V$. Two morphisms from $G(V)$ to the stalk $F_x$ agree: taking the germ at $f(x)$ and then applying the stalk map of $f$; or applying the section map to $F(f^{-1}(V))$ and then taking the germ at $x$.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.stalkMap_germ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/Stalks.lean#L48 "AlgebraicGeometry.PresheafedSpace.stalkMap_germ").
