# The cardinality of the support of a Hahn series

Let $\Gamma$ be a partially ordered set and $R$ a set with a designated zero. A Hahn series $f$ assigns a coefficient $f_\gamma\in R$ to each $\gamma\in\Gamma$; the exponents with nonzero coefficient form a partially well-ordered set (every infinite sequence in it has two terms in order at increasing indices). The **support cardinality** of $f$ is

$$s(f)=\bigl|\{\gamma\in\Gamma:f_\gamma\ne0\}\bigr|.$$

It counts exponents, not distinct coefficient values. The cardinal of the empty support is zero. No arithmetic on $R$ is required.

## Related results

- [Formal Laurent series](https://github.com/facebookresearch/atlas-lean/blob/50f5a611b6f9e4034bc8baf61219a0a4347c5a05/graph/roadmap/RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/bounded-below-coefficients.md)

## Sources

- S. Kuhlmann and M. Serra, [*The automorphism group of a valued field of generalised formal power series*](https://arxiv.org/pdf/2107.03362v3), arXiv:2107.03362v3 (11 April 2022), §2, p. 4, for support of a series over a field with a totally ordered abelian exponent group, and Example 3.6.4(ii), p. 17, for bounding its cardinality. The definition here needs only a partially ordered exponent set and a zero for the coefficients.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.cardSupp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Cardinal.lean#L39 "HahnSeries.cardSupp").
