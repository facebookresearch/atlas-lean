# Universal factorization rings

Fix a polynomial and prescribe two monic factor sizes. Instead of assuming that the factors already exist over the base ring, introduce variables for their lower coefficients and impose the product equations. Maps from the resulting algebra specify ordered factorizations in the target algebra. Inverting the Jacobian selects the pairs that generate the unit ideal in the polynomial ring.

## Coefficients and the universal pair

- [A monic polynomial with independent coefficients](universal-monic-polynomial.md)
- [Algebra maps classify monic polynomials with a prescribed degree slot](monic-polynomial-parameters.md)
- [The coefficient map for multiplying two generic monic polynomials](multiplication-of-coefficients.md)
- [The universal factorization ring for a fixed monic polynomial](factorization-ring.md)
- [The two universal factors multiply to the base-changed polynomial](product-of-universal-factors.md)
- [Maps from the universal ring classify ordered factorizations](maps-and-factorizations.md)
- [The universal factorization ring is finite as a module](finite-over-the-base.md)

## Coprime factors

- [The Jacobian of the coefficient equations is a signed resultant](jacobian-resultant.md)
- [Localizing the universal factorization ring for coprime factors](coprime-factorization-ring.md)
- [The localized universal factors generate the unit ideal](coprime-universal-factors.md)
- [Maps from the localized ring classify coprime factor pairs](maps-and-coprime-factorizations.md)
- [The universal coprime factorization ring is étale over the base](etale-over-the-base.md)

## Related articles

- [Base change of $K[X]/(f)$ along a factorization of $f$ over $K'$](../tensor-product-alg-equiv-pi.md)
- [Hensel lifting of monic coprime factorizations](../../../valuation-rings/henselian-rings-and-hensel-s-lemma/exists-monic-coprime-factorization-of-is.md)
- [Simple roots and coprime factorizations as tests for Henselianity](https://github.com/facebookresearch/atlas-lean/blob/7d261e516b10536593081f929b9b5e7c861cba2c/graph/roadmap/RingTheory/valuation-rings/henselian-local-ring-criteria/polynomial-lifting-criteria.md)
- [A ring Henselian at an ideal](https://github.com/facebookresearch/atlas-lean/blob/017b080a5c7d368e19091031e0ff46b249b366f0/graph/roadmap/RingTheory/valuation-rings/henselian-pairs-and-change-of-ideal/henselian-at-an-ideal.md)
- [Splitting over the coefficient semiring](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/splitting.md)

## Sources

- Letterio Gatto and Taíse Santiago, [*Schubert Calculus on a Grassmann Algebra*](https://doi.org/10.4153/CMB-2009-023-x), *Canadian Mathematical Bulletin* 52 (2009), 200–212, §3.1 (p. 204) and Remark 3.6 (p. 206), for the ordinary universal monic factorization in their graded setting. The remark is not a source for the coprime localization or its étaleness.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: the [coefficient construction and classification of ordered pairs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L390-L449), and the [Jacobian localization and classification of coprime pairs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L531-L591).

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00SQ](https://stacks.math.columbia.edu/tag/00SQ), universal coefficient map and its finiteness.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00UA](https://stacks.math.columbia.edu/tag/00UA), Jacobian of the multiplication equations and the étale locus.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0ALH](https://stacks.math.columbia.edu/tag/0ALH), proof, for the base-change construction.
