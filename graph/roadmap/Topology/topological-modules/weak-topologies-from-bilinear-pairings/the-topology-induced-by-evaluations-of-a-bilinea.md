# The topology induced by evaluations of a bilinear form

Let $k$ be a commutative semiring with a topology, let $E,F$ be $k$-modules, and let $B:E\times F\to k$ be bilinear. A given topology on $E$ is the weak topology for $B$ when it is the topology pulled back from the product $k^F$ by $x\mapsto(y\mapsto B(x,y))$. Equivalently it is the coarsest topology for which all maps $x\mapsto B(x,y)$, with $y$ fixed, are continuous. No topology on $F$ or nondegeneracy of $B$ is required.

## Sources

Source: Mathlib, [`LinearMap.IsWeak`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/IsWeak.lean#L77 "LinearMap.IsWeak").
