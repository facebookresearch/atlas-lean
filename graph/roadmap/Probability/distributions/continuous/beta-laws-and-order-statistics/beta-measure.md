# Beta measure on the real line

For real $a,b$, set $B(a,b)=\Gamma(a)\Gamma(b)/\Gamma(a+b)$, where the
real gamma function is assigned the value zero at nonpositive integers
and division by zero gives zero. The beta measure with parameters $a,b$
is the Borel measure on $\mathbb R$ with Lebesgue density

$$
x\longmapsto
\begin{cases}
\displaystyle\max\!\left\{0,\frac{x^{a-1}(1-x)^{b-1}}{B(a,b)}\right\}
  & 0<x<1,\\
0 & \text{otherwise}.
\end{cases}
$$

The definition takes arbitrary real parameters; the notation
$\mathrm{Beta}(a,b)$ for a probability law uses $a,b>0$.

## Sources

- Mathlib, [*Beta distribution*](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Beta.lean#L32-L137), `ProbabilityTheory.beta`, `betaPDFReal`, `betaPDF`, `betaMeasure` and `isProbabilityMeasureBeta`.
- Mathlib, [*Gamma function*](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L431-L441), `Real.Gamma_neg_nat_eq_zero`.
