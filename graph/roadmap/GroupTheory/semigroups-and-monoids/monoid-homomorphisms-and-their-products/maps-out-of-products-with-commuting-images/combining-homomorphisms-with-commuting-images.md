# Combining homomorphisms with commuting images

Let $M$ and $N$ each have a multiplication with a two-sided identity, and let $P$ be a monoid. Suppose $f:M\to P$ and $g:N\to P$ preserve multiplication and identity, and $f(x)g(y)=g(y)f(x)$ for all $x\in M$ and $y\in N$. Then $(x,y)\mapsto f(x)g(y)$ defines a multiplication- and identity-preserving map from $M\times N$ to $P$, where pairs multiply componentwise.

Source: [Mathlib, `MonoidHom.noncommCoprod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/NoncommCoprod.lean#L83 "MonoidHom.noncommCoprod").
