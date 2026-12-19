# An integral element cleared by one regular denominator is almost integral

Let $\varphi:R\to S$ be a homomorphism of commutative rings with identity, and let $x\in S$ satisfy a monic polynomial over $R$. Assume there is a non-zero-divisor $t\in R$ with $\varphi(t)x\in\varphi(R)$. Then $x$ is almost integral over $R$: some non-zero-divisor $d\in R$ satisfies $\varphi(d)x^n\in\varphi(R)$ for every $n\geq0$. The conclusion asks for one denominator for all powers, not necessarily $t$ itself.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, Lemma 10.37.4, second assertion and its common-denominator argument, Tag 00GX](https://stacks.math.columbia.edu/tag/00GX), for integral elements of the fraction field of a domain. In a general algebra the declaration assumes explicitly that one regular denominator clears $x$.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegral.isAlmostIntegral_of_exists_smul_mem_range](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/AlmostIntegral.lean#L50 "IsIntegral.isAlmostIntegral_of_exists_smul_mem_range").
