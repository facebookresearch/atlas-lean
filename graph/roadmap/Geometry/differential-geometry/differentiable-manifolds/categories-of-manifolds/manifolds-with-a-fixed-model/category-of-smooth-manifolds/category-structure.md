# The category structure on fixed-model manifolds

Let $K$ be a nontrivially normed field, $E$ a normed vector space over $K$, and $H$ a topological space. Fix a model with corners $I:H\to E$ and an order $n\in\mathbb N\cup\{\infty,\omega\}$, where the finite orders include zero, $\infty$ denotes smooth regularity and $\omega$ analytic regularity.

The $C^n$ manifolds modelled on $I$ form a category. An object is a topological space with charts in $H$ whose changes of coordinates are $C^n$ with respect to $I$. An arrow $M\to N$ is a map of class $C^n$ in these manifold structures. The identity of $M$ is $x\mapsto x$; the composite of $f:M\to N$ followed by $g:N\to P$ is $g\circ f$.

Source: Mathlib, [the category structure on manifolds](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Category/MfldCat/OfModel.lean#L78 "ModelWithCorners.MfldCat.instCategory").
