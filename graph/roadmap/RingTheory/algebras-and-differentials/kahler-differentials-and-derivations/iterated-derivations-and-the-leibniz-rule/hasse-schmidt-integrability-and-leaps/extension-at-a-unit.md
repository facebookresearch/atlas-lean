# Extending a prescribed sequence by one at a unit

Let $k$ be a commutative ring of positive characteristic, $A$ a commutative $k$-algebra and $m>1$ an integer with $m\cdot 1_k$ a unit of $k$. For every Hasse–Schmidt sequence $D$ on $A$ over $k$ of length $m-1$ there exists a length-$m$ Hasse–Schmidt sequence $D'$ on the same algebra over $k$ such that

$$
D'_i=D_i\qquad(0\leq i<m).
$$

## Depends on

- [The additive order of one determines the characteristic](../../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md), for the characteristic convention.
- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [First isomorphism theorem for commutative rings](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/first-isomorphism-theorem-for-rings.md), for the quotient by the kernel of polynomial evaluation.
- `Algebra.Generators.self`, `Algebra.Generators.aeval_val_surjective` and `Ideal.quotientKerAlgEquivOfSurjective` for a polynomial presentation as a base algebra, with no finiteness assumption.
- [Lifting higher derivations through a polynomial presentation](sequences-on-a-quotient.md), both for lifting the prescribed sequence and for reduction after correction.
- [Finite higher derivations on a polynomial algebra extend indefinitely](polynomial-integrals.md), without imposing an ideal condition on the new coefficient.
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Correcting the last component along an ideal](top-degree-correction.md)

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1.2, Corollary 1.21 and Proposition 1.22, p. 7; §2, the standing assumption of positive characteristic, Lemma 2.1 and its proof, pp. 12–13, for extension of the prescribed sequence. Published in [*Journal of Pure and Applied Algebra* **224** (2020), article 106209](https://doi.org/10.1016/j.jpaa.2019.106209) (not read; unverified).
- Tirado Hernández, same work, [Seville manuscript](https://idus.us.es/server/api/core/bitstreams/1929b720-6b22-46a7-83cf-c32076d10eba/content), Corollary 1.22 and Proposition 1.23, p. 7, and the standing assumption of §2 and Lemma 2.1 with proof, p. 12.
- L. Narváez Macarro, [*Hasse–Schmidt derivations versus classical derivations*](https://arxiv.org/pdf/1810.08075v2), *A Panorama of Singularities*, Contemporary Mathematics **742** (2020), 157–179. Locations in arXiv:1810.08075v2 (7 January 2020): §3.1, pp. 17–18, for the derivation step.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.Generators.self](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Extension/Generators.lean#L158), [Algebra.Generators.aeval_val_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Extension/Generators.lean#L103) and [Ideal.quotientKerAlgEquivOfSurjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L551), for the polynomial presentation only.
