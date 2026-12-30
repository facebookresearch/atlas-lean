# Ordinal rank in a product order

Let $P$ and $Q$ be posets with well-founded strict orders. Give $P\times Q$ the coordinatewise order: $(p,q)\le(p',q')$ if and only if $p\le p'$ and $q\le q'$. Writing $h_X$ for the ordinal rank in the indicated order $X$, for every $p\in P$ and $q\in Q$ one has

$$
h_{P\times Q}(p,q)=h_P(p)\oplus h_Q(q).
$$

Here $\oplus$ is the natural sum of ordinals: it adds coefficients at matching exponents in base-$\omega$ Cantor normal form, treating missing coefficients as zero.

## Depends on

- [Level of a well-founded partial order](../../../../../SetTheory/infinitary-combinatorics/aronszajn-suslin-and-special-trees/trees-in-set-theory/level-of-a-well-founded-partial-order.md)

## Proof depends on

- [Recursion for the natural sum of ordinals](recursion-for-natural-ordinal-sum.md)

## Sources

- Hans Schoutens, "The theory of ordinal length", Beitr. Algebra Geom. 57 (2016), 67–118, doi:10.1007/s13366-014-0229-z; arXiv:1309.6694v1, Theorem 12.2, equation (28), p. 27.
