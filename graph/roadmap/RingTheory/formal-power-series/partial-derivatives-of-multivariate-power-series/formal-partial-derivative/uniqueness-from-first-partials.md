# First partial derivatives and the constant coefficient determine a series

Let $R$ be a commutative ring with identity in which the additive map $a\mapsto na$ is injective for every positive integer $n$. Let $I$ be any set and $f,g\in R[[X_j:j\in I]]$. If $f$ and $g$ have the same constant coefficient and $D_i f=D_i g$ for every $i\in I$, then $f=g$. Here $D_i$ is the first formal partial derivative in $X_i$.

The hypothesis on $R$ requires cancellation of positive integer multiples, not that those integers have reciprocals. The assertion is uniqueness for two given series, not existence of a series with prescribed derivatives.

## Related results

- [Factorial times a coefficient is a constant term of an iterated derivative](../factorial-smul-coeff-eq-constant-coeff-i.md)

## Sources

- B. Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), the paragraph following Definition 3.8 and Example 3.9 on p. 11, for uniqueness from value at zero and derivative over a characteristic-zero field in one variable; Definition 8.12 on p. 47 is the finite-variable partial. The pinned statement has the additive-injectivity hypothesis above and allows any set of variables.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.pderiv.ext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Derivative.lean#L169 "MvPowerSeries.pderiv.ext").
