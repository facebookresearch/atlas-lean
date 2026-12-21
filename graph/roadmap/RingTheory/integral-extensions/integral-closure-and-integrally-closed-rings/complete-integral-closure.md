# Complete integral closure in a commutative algebra

For a commutative unital $R$-algebra $S$ with structure map $\varphi$ from a commutative ring $R$, the **complete integral closure of $R$ in $S$** is the $R$-subalgebra whose elements are the $x\in S$ for which some non-zero-divisor $d$ of $R$ has $\varphi(d)x^n\in\varphi(R)$ for every $n\in\mathbb N$. The denominator is chosen for each $x$, not once for the whole subalgebra.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, Lemma 10.37.4, first assertion and proof, Tag 00GX](https://stacks.math.columbia.edu/tag/00GX), for closure under sums and products in the fraction field of a domain; the pinned construction is a subalgebra for arbitrary commutative unital $R$-algebras.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [completeIntegralClosure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/AlmostIntegral.lean#L32 "completeIntegralClosure").
