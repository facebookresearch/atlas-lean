# One denominator clears a selected finite family

Let $R$ and $S$ be commutative semirings with identity, let $M$ be a multiplicative submonoid of $R$, and let the structure map $\ell:R\to S$ exhibit $S$ as the localization of $R$ at $M$. Let $x:J\to S$ be any function and $F\subseteq J$ a finite set. There exists $d\in M$ such that

$$\text{for every }i\in F\text{ there is }a_i\in R\text{ with }\ell(a_i)=\ell(d)x(i).$$

The same $d$ works for all selected indices; $J$ itself may be infinite. When $F$ is empty no equation is imposed. The conclusion does not specify a least denominator.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 6.7, p. 27, for choosing one nonzero denominator for the finitely many coefficients of an equation in the fraction field of an integral domain. The conclusion used here is about the coefficients, not about making a root integral.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsLocalization.exist_integer_multiples](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integer.lean#L89 "IsLocalization.exist_integer_multiples").
