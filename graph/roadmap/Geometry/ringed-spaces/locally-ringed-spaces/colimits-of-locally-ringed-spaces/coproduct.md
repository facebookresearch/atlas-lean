# The coproduct of a family

Let $(X_i)_{i\in I}$ be a family of locally ringed spaces whose index set $I$ is in bijection with a set in the universe of the spaces; $I$ may be empty. Form the coproduct $C$ of the underlying ringed spaces, with its induced locally ringed space structure and canonical maps $j_i:X_i\to C$.

These maps exhibit $C$ as a coproduct in locally ringed spaces: for every locally ringed space $T$ and family of morphisms $a_i:X_i\to T$ there is exactly one morphism $h:C\to T$ satisfying $h\circ j_i=a_i$ for every $i$.

Source: Mathlib, [`AlgebraicGeometry.LocallyRingedSpace.coproductCofanIsColimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace/HasColimits.lean#L86 "AlgebraicGeometry.LocallyRingedSpace.coproductCofanIsColimit").
