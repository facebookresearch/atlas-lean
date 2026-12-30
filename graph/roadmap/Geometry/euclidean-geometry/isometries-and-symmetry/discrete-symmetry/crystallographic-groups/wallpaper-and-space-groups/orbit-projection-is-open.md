# Orbit projections are open

Let a group $G$ act by homeomorphisms on a topological space $Y$. Give the set $Y/G$ of orbits the quotient topology from the projection $p:Y\to Y/G$. For every open subset $U$ of $Y$, the image $p(U)$ is open in $Y/G$.

## Sources

- Ronald Brown and Philip J. Higgins, "The fundamental groupoid of the quotient of a Hausdorff space by a discontinuous action of a discrete group is the orbit groupoid of the induced action", University of Wales, Bangor, Maths Preprint 02.25 (2002), arXiv:math/0212271v1, §1, Proposition 1.2, p. 2.
- The mathlib Community, *mathlib4*, [`isOpenMap_quotient_mk'_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ConstMulAction.lean#L608-L612), for a group action in which [each group element acts by a continuous map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ConstMulAction.lean#L60-L62).
