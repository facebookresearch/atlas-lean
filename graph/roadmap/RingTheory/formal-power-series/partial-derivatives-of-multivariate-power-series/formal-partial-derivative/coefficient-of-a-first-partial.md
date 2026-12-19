# The coefficient shift for one formal partial derivative

Let $R$ be a commutative semiring with identity and $I$ any set of variables. For $i\in I$, let $D_i$ denote formal differentiation with respect to $X_i$. For a series $f$ and a finitely supported exponent vector $\alpha:I\to\mathbb N$, let $[X^\alpha]f$ denote its coefficient. Let $e_i$ have value one at $i$ and zero elsewhere. Then

$$[X^\alpha]D_i f=([X^{\alpha+e_i}]f)\,((\alpha_i+1)1_R).$$

Thus the input coefficient lies one step *above* the requested output in the differentiated coordinate. The integer multiplier is interpreted in $R$; no division by it is asserted.

## Related results

- [Factorial-weighted coefficient of an iterated partial derivative](../factorial-smul-coeff-iterated-pderiv.md)

## Sources

- B. Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Definitions 3.8 and 8.12, pp. 11 and 47: the termwise univariate rule and its application with the other variables held fixed. The pinned coefficient formula does not require field coefficients or a finite variable set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.coeff_pderiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Derivative.lean#L127 "MvPowerSeries.coeff_pderiv").
