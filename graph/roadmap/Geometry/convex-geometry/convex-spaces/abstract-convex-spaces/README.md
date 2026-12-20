# Abstract convex spaces

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities. For a set $X$, let $D(X)$ consist of finitely supported nonnegative $R$-valued weights on $X$ of total one. A convex structure on $X$ is an operation $b:D(X)\to X$. It must send the unit weight at each $x$ to $x$. For weights $A\in D(D(X))$, averaging the points $b(w)$ with weights $A(w)$ must give $b(v)$, where $v(x)=\sum_w A(w)w(x)$. In the first average, the weights of coincident points are added.

## Idea

One may average in stages without changing the final point. For instance, averaging two weighted groups of points and then averaging the two results gives the same point as distributing the outer weights among the original points. The points themselves need no addition law.

## Statements

- [The unit-weight and iterated-average laws (`Convexity.ConvexSpace`)](the-unit-weight-and-iterated-average-laws.md)

## In Mathlib

- [Affine combinations give an affine space over a module over a strict ordered ring a convex structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/AffineSpace.lean#L107 "Convexity.ConvexSpace.ofAddTorsor")
- [Weighted sums give a semimodule over a strict ordered semiring a convex structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Module.lean#L46 "Convexity.ConvexSpace.ofModule")
- [The first coordinate of a convex combination in a product is the combination of the first coordinates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Prod.lean#L32 "Prod.fst_sConvexComb")
