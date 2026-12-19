# Renaming and forgetting formal series variables

Let $R$ be a commutative semiring and let $f:S\to T$ be a map with finite fibers: for each $t\in T$, only finitely many $s$ satisfy $f(s)=t$. Renaming along $f$ is the $R$-algebra homomorphism from the formal power series ring $R[[X_s:s\in S]]$ to $R[[Y_t:t\in T]]$ that replaces each variable $X_s$ by $Y_{f(s)}$. Neither index set needs to be finite.

## Idea

Two variable maps give different rules for coefficients. Identifying variables can make several monomials coincide, so their coefficients must be added; the finiteness of the fibers keeps each of these sums finite. By contrast, to forget variables outside a chosen subset, set them to zero: a monomial using even one of them disappears. Along an injection, forgetting the extra variables after renaming gives back the original series. In the formulas of the statements, $[X^a]P$ denotes the coefficient of the monomial with exponent vector $a$ in $P$. The inclusion [Embed Tail](../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/embed-tail.md), which shifts a finite list of variables by one position, is a particular renaming.

## Statements

- [Renaming formal variables along a map with finite fibers](renaming-algebra-map.md)
- [Adding coefficients when renamed monomials coincide](coefficients-after-identification.md)
- [Setting variables outside an embedding to zero](setting-outside-variables-to-zero.md)
- [Reading a coefficient after setting outside variables to zero](reading-a-coefficient.md)
- [Forgetting extra variables after renaming recovers the series](recovering-the-original-series.md)

## Sources

- Benjamin Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), Definition 8.1(i), p. 42, for coefficient notation with finitely many variables over a field only. The five articles give the pinned results over commutative semirings.
