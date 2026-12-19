# Over a Noetherian ring almost integrality implies integrality when regular denominators stay regular

Let $R$ be a Noetherian commutative ring with identity, let $S$ be a commutative unital $R$-algebra, and write $\varphi:R\to S$ for its structure map. Suppose that for every non-zero-divisor $r$ of $R$, the element $\varphi(r)$ is a non-zero-divisor of $S$. If $x\in S$ is almost integral over $R$, then $x$ satisfies a monic polynomial with coefficients in $R$. The assumption on $\varphi$ concerns all regular elements of $R$; neither ring is required to be a domain.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, Lemma 10.37.4, final assertion and proof, Tag 00GX](https://stacks.math.columbia.edu/tag/00GX), for a Noetherian domain in its fraction field. The declaration needs a Noetherian base and preservation of non-zero-divisors, not a field as target.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsAlmostIntegral.isIntegral_of_nonZeroDivisors_le_comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/AlmostIntegral.lean#L87 "IsAlmostIntegral.isIntegral_of_nonZeroDivisors_le_comap").
