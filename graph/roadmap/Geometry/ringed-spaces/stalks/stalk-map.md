# The stalk map of a morphism

Let $C$ be a category with all small colimits, and let $f:(X,F)\to(Y,G)$ be a morphism of $C$-valued presheafed spaces. The underlying point sets lie in the universe of the hom-sets of $C$; ‘small’ refers to that universe. For $x\in X$ it induces a morphism $f_x^\#:G_{f(x)}\to F_x$ in $C$, where each stalk is the colimit over shrinking open neighbourhoods of its point. The construction first applies the stalk at $f(x)$ to $G\to f_*F$, then uses inverse images of neighbourhoods to map $(f_*F)_{f(x)}$ to $F_x$.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.Hom.stalkMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/Stalks.lean#L42 "AlgebraicGeometry.PresheafedSpace.Hom.stalkMap").
