# Support cardinality of a sum

Let $\Gamma$ be a partially ordered set and $R$ an additive monoid. For Hahn series $f,g$ over $R$ with exponents in $\Gamma$, let $s$ count the exponents with nonzero coefficient. Then

$$s(f+g)\le s(f)+s(g),$$

where the addition on the right is cardinal addition. The sum on the left uses the coefficient addition in its given order; that addition need not be commutative.

## Sources

- S. Kuhlmann and M. Serra, [*The automorphism group of a valued field of generalised formal power series*](https://arxiv.org/pdf/2107.03362v3), arXiv:2107.03362v3 (11 April 2022), §2, p. 4, for coefficientwise addition in a Hahn field. The cardinal inequality with additive-monoid coefficients is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.cardSupp_add_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Cardinal.lean#L83 "HahnSeries.cardSupp_add_le").
