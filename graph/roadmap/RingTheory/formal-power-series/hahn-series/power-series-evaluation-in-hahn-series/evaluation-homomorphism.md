# Evaluation from ordinary power series to Hahn series

Let $R$ be a commutative ring with identity and $\Gamma$ a linearly ordered cancellative commutative additive monoid whose order is invariant under translation. The order of a nonzero Hahn series is its least supported exponent; the zero series has order $+\infty$. Every $x\in R[[t^\Gamma]]$ specifies an $R$-algebra homomorphism

$$E_x:R[[X]]\longrightarrow R[[t^\Gamma]].$$

It sends $f=\sum_{n\geq0}a_nX^n$ to the Hahn sum of the family $(a_n\cdot p_n)_{n\ge0}$, with $p_n=x^n$ at positive order and $(p_n)=(1,0,0,\ldots)$ otherwise. When $\operatorname{ord}(x)>0$ this is $\sum_{n\geq0}^{\mathrm H} a_n x^n$. For nonpositive order the construction uses the family at zero instead; its value is the constant series $a_0$.

## Related results

- [The evaluation family at zero sums to the constant term](sum-at-the-zero-argument.md)
- [The product rule for sums of evaluation families](multiplication-of-evaluation-families.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), 9 December 2008, §3.4, p. 8, in the paragraph before Corollary 16, for substituting infinitesimal generalized series with a common coefficient ring. The total definition outside that range is from Mathlib, not the paper.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.heval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L166 "PowerSeries.heval").
