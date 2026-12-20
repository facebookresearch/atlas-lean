# Homotopy classes of generalized loops on a cube

Fix a point $x$ in a topological space $X$ and any index set $J$. Form the product cube $[0,1]^J$, with boundary the tuples having at least one coordinate equal to $0$ or $1$. The corresponding set of generalized homotopy classes consists of continuous maps from the cube to $X$ that equal $x$ on its boundary, modulo homotopies that keep this boundary fixed throughout. For $n$ coordinates this is $\pi_n(X,x)$; when there are no coordinates, the cube has one point and the boundary is empty. In that case the set of classes is naturally in bijection with the path components of $X$.

## Sources

Source: Mathlib, [`HomotopyGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/HomotopyGroup.lean#L440 "HomotopyGroup"). The empty-index bijection is [`homotopyGroupEquivZerothHomotopyOfIsEmpty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/HomotopyGroup.lean#L473 "homotopyGroupEquivZerothHomotopyOfIsEmpty").
