# The M-type of a polynomial functor

Let $F$ be a polynomial specified by a type of shapes and a type of child positions for each shape. An element of its M-type consists of a tree approximation for each natural depth $n$, together with agreement between the approximations at depths $n$ and $n+1$. At depth zero nothing is exposed. At successor depth an approximation gives a root shape and one approximation of the previous depth at each child position. Agreement means that the two agree wherever the shallower one exposes a node.

## Sources

- Mathlib, [`PFunctor.M`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/PFunctor/Univariate/M.lean#L151 "PFunctor.M").
