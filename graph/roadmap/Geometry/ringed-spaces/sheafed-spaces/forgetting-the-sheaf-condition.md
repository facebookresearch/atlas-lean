# Forgetting the sheaf condition is fully faithful

For any category $C$ and any two $C$-valued sheafed spaces $X$ and $Y$ with presheaves $F_X$ and $F_Y$, forgetting the sheaf condition induces a bijection from the morphisms $X\to Y$ of sheafed spaces to the morphisms between their underlying presheafed spaces. Its inverse sends a morphism of presheafed spaces, given by a continuous map $f:X\to Y$ and natural maps $F_Y(V)\to F_X(f^{-1}(V))$ on opens $V\subseteq Y$, to the morphism of sheafed spaces with the same $f$ and the same maps.

Source: Mathlib, [`AlgebraicGeometry.SheafedSpace.fullyFaithfulForgetToPresheafedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/SheafedSpace.lean#L103 "AlgebraicGeometry.SheafedSpace.fullyFaithfulForgetToPresheafedSpace").
