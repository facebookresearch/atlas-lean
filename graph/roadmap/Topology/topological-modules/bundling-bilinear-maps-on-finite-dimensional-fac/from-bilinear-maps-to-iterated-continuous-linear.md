# From bilinear maps to iterated continuous linear maps

Let $k$ be a complete nontrivially normed field and let $E,F,G$ be topological vector spaces over $k$, with continuous addition, negation and scalar multiplication. Suppose $E$ and $F$ are finite dimensional and Hausdorff. A bilinear map $b:E\times F\to G$ defines a continuous linear map from $E$ to the space of continuous linear maps $F\to G$ with its topology of bounded convergence. The map sends $x$ to $y\mapsto b(x,y)$. No corresponding finiteness or separation assumption is required of $G$.

## Sources

Source: Mathlib, [`LinearMap.toContinuousBilinearMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/FiniteDimensionBilinear.lean#L36 "LinearMap.toContinuousBilinearMap").
