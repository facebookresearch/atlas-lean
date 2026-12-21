# The indeterminate evaluates to a Hahn series of positive order

Let $R$ be a commutative ring with identity and $\Gamma$ a linearly ordered cancellative commutative additive monoid whose order is invariant under translation. The order of a nonzero Hahn series is its least supported exponent; the zero series has order $+\infty$. Suppose $x\in R[[t^\Gamma]]$ has strictly positive order. Then the Hahn evaluation homomorphism $E_x:R[[X]]\to R[[t^\Gamma]]$ sends the indeterminate to $x$:

$$E_x(X)=x.$$

## Related results

- [Evaluation from ordinary power series to Hahn series](evaluation-homomorphism.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), 9 December 2008, §3.4, p. 8, in the paragraph before Corollary 16, for substituting infinitesimal generalized series with a common coefficient ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.heval_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L198 "PowerSeries.heval_X").
