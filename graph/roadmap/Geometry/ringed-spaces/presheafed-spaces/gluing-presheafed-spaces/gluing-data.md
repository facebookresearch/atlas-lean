# Gluing data for presheafed spaces

Fix a category $C$. A gluing datum specifies a set $I$ of indices, $C$-valued presheafed spaces $U_i$ for $i\in I$, and presheafed spaces $V_{ij}$ for ordered pairs in $I$. The index set and the underlying spaces are small in the universe of the hom-sets of $C$. The following maps and conditions are part of the datum:

- Each $f_{ij}:V_{ij}\to U_i$ is a monomorphism and an open immersion: it embeds the space as an open subspace, and the induced map on presheaf values over the image of every open of $V_{ij}$ is an isomorphism. Each $f_{ii}$ is an isomorphism.
- Each pair has a transition morphism $t_{ij}:V_{ij}\to V_{ji}$, with $t_{ii}$ the identity.
- For every triple, the pullback $P_{ijk}=V_{ij}\times_{U_i}V_{ik}$ of $f_{ij}$ and $f_{ik}$ exists. There is a map $s_{ijk}:P_{ijk}\to P_{jki}$. If $p_1,p_2$ denote first and second projections on the respective pullbacks, then $p_2\circ s_{ijk}=t_{ij}\circ p_1$ as maps to $V_{ji}$.
- Cycling all the way around gives $s_{kij}\circ s_{jki}\circ s_{ijk}=\mathrm{id}_{P_{ijk}}$ for every triple, including triples with repeated indices. There is no requirement that $I$ be nonempty.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.GlueData`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/PresheafedSpace/Gluing.lean#L96 "AlgebraicGeometry.PresheafedSpace.GlueData").
