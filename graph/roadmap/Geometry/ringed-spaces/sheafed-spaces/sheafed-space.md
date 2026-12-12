# A space with a sheaf

Fix a category $C$. A $C$-valued sheafed space consists of a topological space $X$ and a contravariant functor $F$ from its open sets, ordered by inclusion, to $C$, satisfying the sheaf condition. For every object $A$ of $C$ and every open cover $(U_i)$ of an open set $U$, maps $A\to F(U_i)$ agreeing after restriction to each overlap come from exactly one map $A\to F(U)$. This includes the empty cover of the empty set.

Source: Mathlib, [`AlgebraicGeometry.SheafedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/SheafedSpace.lean#L43 "AlgebraicGeometry.SheafedSpace").
