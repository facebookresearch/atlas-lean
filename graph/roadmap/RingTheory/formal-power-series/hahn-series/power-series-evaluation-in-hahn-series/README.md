# Evaluating an ordinary power series at a Hahn series

Let $R$ be a commutative ring with identity and $\Gamma$ a linearly ordered cancellative commutative additive monoid whose order is invariant under translation. The order of a nonzero Hahn series is its least supported exponent; the zero series has order $+\infty$. Every $x\in R[[t^\Gamma]]$ specifies an $R$-algebra homomorphism

$$E_x:R[[X]]\longrightarrow R[[t^\Gamma]].$$

It sends $f=\sum_{n\geq0}a_nX^n$ to the Hahn sum of the family $(a_n\cdot p_n)_{n\ge0}$, with $p_n=x^n$ at positive order and $(p_n)=(1,0,0,\ldots)$ otherwise. When $\operatorname{ord}(x)>0$ this is $\sum_{n\geq0}^{\mathrm H} a_n x^n$. For nonpositive order the construction uses the family at zero instead; its value is the constant series $a_0$.

## Idea

At a Hahn series of positive order the indexed terms of a power series form a summable family. At nonpositive order the definition uses a separate constant-term convention, not an infinite sum of the actual powers.

## Statements

- [Evaluation from ordinary power series to Hahn series](evaluation-homomorphism.md)
- [The terms of a power series at a positive-order Hahn series](terms-at-positive-order.md)
- [The evaluation family outside positive order](family-at-nonpositive-order.md)
- [The evaluation family at zero sums to the constant term](sum-at-the-zero-argument.md)
- [The product rule for sums of evaluation families](multiplication-of-evaluation-families.md)
- [The indeterminate evaluates to a Hahn series of positive order](image-of-the-indeterminate.md)
- [Hahn evaluation fixes constant series](image-of-a-scalar.md)
- [A coefficient of Hahn evaluation is a finite sum](coefficient-at-an-exponent.md)
- [Hahn evaluation preserves the coefficient at exponent zero](coefficient-at-zero.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), 9 December 2008, §3.1, p. 4, equation (2), for the coefficientwise sum; §3.4, p. 8, the construction preceding Corollary 16 and part (a), for substitution at infinitesimal arguments and its multiplicativity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the two branches of the evaluation family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L49-L65) and [the Hahn evaluation map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L163-L167), including the convention outside positive order.
