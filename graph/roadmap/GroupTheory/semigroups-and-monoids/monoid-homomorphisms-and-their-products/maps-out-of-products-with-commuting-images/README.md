# Maps out of products with commuting images

Let $M$ and $N$ each have a multiplication with a two-sided identity, and let $P$ be a monoid. Suppose $f:M\to P$ and $g:N\to P$ preserve multiplication and identity, and $f(x)g(y)=g(y)f(x)$ for all $x\in M$ and $y\in N$. Then $(x,y)\mapsto f(x)g(y)$ defines a multiplication- and identity-preserving map from $M\times N$ to $P$, where pairs multiply componentwise.

## Idea

Restrict a homomorphism on the product to the pairs $(x,1)$ and $(1,y)$. Those pairs commute, and multiplying them recovers $(x,y)$, so the restrictions recover the original map.

Sources:

- [Mathlib, `MonoidHom.noncommCoprod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/NoncommCoprod.lean#L83 "MonoidHom.noncommCoprod").
- [Mathlib, `MonoidHom.noncommCoprod_unique`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/NoncommCoprod.lean#L104 "MonoidHom.noncommCoprod_unique").

## Statements

- [Combining homomorphisms with commuting images](combining-homomorphisms-with-commuting-images.md)
- [Combining a finite family of commuting factor maps](combining-a-finite-family-of-commuting-factor-ma.md) — For monoid factors this extends the binary construction to any finite family, requiring commutation only across different factors.
