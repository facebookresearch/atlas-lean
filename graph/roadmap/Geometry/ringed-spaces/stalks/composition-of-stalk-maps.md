# The stalk map of a composite

Let $C$ be a category with all small colimits. The underlying point sets lie in the universe of the hom-sets of $C$; ‘small’ refers to that universe. For composable morphisms $f:(X,F)\to(Y,G)$ and $g:(Y,G)\to(Z,H)$ of $C$-valued presheafed spaces and $x\in X$, the stalk map $(g\circ f)^\#_x:H_{g(f(x))}\to F_x$ is $f^\#_x\circ g^\#_{f(x)}$.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.stalkMap.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/Stalks.lean#L124 "AlgebraicGeometry.PresheafedSpace.stalkMap.comp").
