# Existence of small colimits

Let $J$ be a small category and $F$ a diagram of locally ringed spaces indexed by $J$. Smallness means the objects and the arrows between any two of them lie in the universe used for the spaces. There exist a locally ringed space $C$ and morphisms $i_j:F(j)\to C$ compatible with every arrow of $J$.

For any locally ringed space $T$ and any compatible family $a_j:F(j)\to T$, there is exactly one morphism $h:C\to T$ with $h\circ i_j=a_j$ for every $j$. This includes the empty diagram.

Source: Mathlib, [`AlgebraicGeometry.LocallyRingedSpace.instHasColimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace/HasColimits.lean#L322 "AlgebraicGeometry.LocallyRingedSpace.instHasColimits").
