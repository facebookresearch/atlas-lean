# The data of a fixed-model manifold

Let $K$ be a nontrivially normed field, $E$ a normed vector space over $K$, and $I:H\to E$ a model with corners on a topological space $H$. Fix a regularity order $n$: a nonnegative integer, $\infty$ (smooth), or $\omega$ (analytic).

An object consists of a set $M$ with a topology and an atlas of homeomorphisms between open parts of $M$ and open parts of $H$. At each $x\in M$ there is a chosen chart in the atlas whose domain contains $x$. On overlaps the changes of charts, expressed in $E$ through $I$, must be of class $C^n$ in both directions. There is no requirement that $M$ be nonempty, Hausdorff or second countable.

Source: Mathlib, [the structure of a manifold object](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Category/MfldCat/OfModel.lean#L35 "ModelWithCorners.MfldCat").
