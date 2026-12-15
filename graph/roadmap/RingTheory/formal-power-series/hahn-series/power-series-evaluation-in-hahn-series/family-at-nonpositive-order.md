# The evaluation family outside positive order

Let $R$ be a commutative ring with identity, $V$ a commutative $R$-algebra, and $\Gamma$ a linearly ordered cancellative commutative additive monoid whose order is invariant under translation. The order of a nonzero Hahn series is its least supported exponent; the zero series has order $+\infty$. For $x\in V[[t^\Gamma]]$ and $f\in R[[X]]$, write $F_x(f)$ for the family $(a_n\cdot p_n)_{n\ge0}$, where $a_n$ is the coefficient of $X^n$ in $f$. For $\operatorname{ord}(x)>0$ put $p_n=x^n$; otherwise put $p_0=1$ and $p_n=0$ for $n>0$. If $\operatorname{ord}(x)\leq0$, the family is defined as it is at the zero argument:

$$F_x(f)=F_0(f).$$

This is a convention for the evaluation family. It is not a claim that the actual powers of $x$ are formally summable.

## Related results

- [The terms of a power series at a positive-order Hahn series](terms-at-positive-order.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.powerSeriesFamily_of_not_orderTop_pos](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L53 "HahnSeries.SummableFamily.powerSeriesFamily_of_not_orderTop_pos").
