# Unital homomorphisms preserve binomial coefficients

Let $R$ and $S$ be rings with identity, each equipped with a binomial structure. Every unital ring homomorphism $f:R\to S$ satisfies

$$
f\!\left(\binom{x}{n}\right)=\binom{f(x)}{n}
\qquad(x\in R,\ n\geq0).
$$

Neither ring is required to be commutative.

## Sources

- G. Horel, [*Binomial rings and homotopy theory*](https://arxiv.org/pdf/2211.02349v1), arXiv:2211.02349v1, §1, p. 3, paragraph after Remark 1.3, where all ring homomorphisms are morphisms between classical commutative binomial rings; the declaration also covers noncommutative rings.
- Mathlib: [Ring.map_choose](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Binomial.lean#L538 "Ring.map_choose").
