# Support cardinality of a product

Let $\Gamma$ be a partially ordered commutative additive monoid in which every translation preserves and reflects the order. Take coefficients in a semiring $R$ whose multiplication need not have an identity or be associative or commutative: addition is a commutative monoid operation and multiplication distributes on both sides and absorbs zero. Write $s(f)$ for the cardinality of the set of exponents with nonzero coefficient in a Hahn series $f$. For every pair $f,g$ of Hahn series over these data,

$$s(fg)\le s(f)\,s(g).$$

The product on the right is cardinal multiplication, counting ordered pairs of supported exponents, not their sums with multiplicity in the resulting support.

## Sources

- S. Kuhlmann and M. Serra, [*The automorphism group of a valued field of generalised formal power series*](https://arxiv.org/pdf/2107.03362v3), arXiv:2107.03362v3 (11 April 2022), §2, p. 4, for the convolution formula in a field with a totally ordered abelian exponent group. The stated cardinal bound and weaker hypotheses are from the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.cardSupp_mul_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Cardinal.lean#L93 "HahnSeries.cardSupp_mul_le").
