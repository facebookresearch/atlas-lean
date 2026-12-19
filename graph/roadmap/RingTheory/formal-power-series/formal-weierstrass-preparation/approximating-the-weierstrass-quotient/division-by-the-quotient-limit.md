# The limit quotient and the polynomial remainder give exact division

Let $A$ be a commutative ring with identity, complete and separated for the powers of an ideal $I$. Let $g\in A[[X]]$, and let $d$ be the first index with a nonzero coefficient of $g$ modulo $I$, taking $d=0$ if the reduced series is zero. Assume the coefficient $g_d$ is a unit of $A$.

For any $f\in A[[X]]$, form the coefficientwise limit $q$ of [the quotient approximants](quotient-iteration.md). Let $r\in A[X]$ retain just the coefficients in degrees $0$ through $d-1$ of $f-gq$. These particular $q,r$ satisfy

$$f=gq+r,\qquad \deg r<d.$$

The polynomial is viewed as a formal series in the equality. If $d=0$, the truncation is empty and $r=0$; the zero polynomial has degree $-\infty$. The ideal need not be maximal and the ring need not be local.

## Related results

- [Correcting an approximate quotient with the shifted divisor](quotient-iteration.md)
- [The coefficientwise limit agrees with each quotient approximant](coefficientwise-quotient-limit.md)
- [Quotient and remainder in formal Weierstrass division](../division-pair.md)
- [Formal Weierstrass division over a complete local ring](../division-existence.md)

## Sources

- Marcel Mohyla, [*The Iwasawa Algebra*](https://math.uni.lu/~wiese/teaching/Iwasawa-files/IwasawaAlgebra.pdf), 14 May 2008, proof of Theorem 4.2, p. 2, for a coefficientwise lifting proof over $A=\mathbb Z_p$, $I=(p)$, with divisor nonzero modulo $p$ and remainder in $\mathbb Z_p[X]$. The arbitrary-ideal statement about the specific quotient and remainder above is the Mathlib theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.IsWeierstrassDivisorAt.isWeierstrassDivisionAt_div_mod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L295 "PowerSeries.IsWeierstrassDivisorAt.isWeierstrassDivisionAt_div_mod").
