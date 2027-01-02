# Finite exponent staircases and their outside corners

Let $D\subseteq\mathbb N^n$ be a finite exponent staircase with $n\ge 1$, and let $E(D)$ be its set of outside corners. The natural numbers include zero and $D$ may be empty.

The complement of $D$ is the union of the translates of $\mathbb N^n$ by the outside corners of $D$:

$$
\mathbb N^n\setminus D=\bigcup_{\beta\in E(D)}(\beta+\mathbb N^n),
\qquad \beta+\mathbb N^n=\{\beta+\gamma:\gamma\in\mathbb N^n\}.
$$

Addition is coordinatewise.

## Depends on

- [Finite exponent staircases](finite-exponent-staircases.md)
- [Outside corners of a finite staircase](outside-corners.md)

## Proof depends on

- [Outside corners are exactly the minimal outside exponents](minimal-outside-exponents.md)
- [Every nonempty set of natural numbers has a least element](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-ordering-naturals.md)
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md)

## Expansion

The predecessor tests for staircases and outside corners, the minimality criterion for corners and the well-ordering of the natural numbers.

## Sources

- Mathias Lederer, [*The vanishing ideal of a finite set of closed points in affine space*](https://arxiv.org/pdf/math/0604133v2), J. Pure Appl. Algebra 212 (2008), 1116–1133; arXiv:math/0604133v2, §2, definition of the finite sets and their limiting set, p. 5, including the characterization by translates.
