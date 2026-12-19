# Cotangent dimension at most one characterizes principal maximal ideals

Let $R$ be a commutative Noetherian local ring with identity, with $1\ne0$. Let $\mathfrak m$ be its unique maximal ideal and $k=R/\mathfrak m$ its residue field. Then

$$\dim_k(\mathfrak m/\mathfrak m^2)\le 1\quad\Longleftrightarrow\quad \mathfrak m=Rx\text{ for some }x\in R.$$

The generator on the right need not be nonzero: the zero maximal ideal of a field is principal. There is no assumption that $R$ is an integral domain or that the generator is a non-zero-divisor.

## Related results

- [The minimum number of generators over a local ring](../../modules/nakayama-and-finite-modules/generator-number.md)
- [Regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md)
- [Equivalent conditions for a Noetherian local domain to be a DVR](https://github.com/facebookresearch/atlas-lean/blob/6e1014c77afdddf2beee6a453635a497c75b9edf/graph/roadmap/RingTheory/valuation-rings/discrete-valuation-rings/dimension-one-characterizations.md)
- [Localization at a height-one prime is a DVR](../../valuation-rings/discrete-valuation-rings-at-height-one-primes/is-discrete-valuation-ring-of-height-eq.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03, Corollary 3.10, p. 12, for testing generators of a finitely generated module over a local ring after reduction modulo its maximal ideal.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalRing.finrank_cotangentSpace_le_one_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L395 "IsLocalRing.finrank_cotangentSpace_le_one_iff").
