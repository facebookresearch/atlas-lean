# Universal factorization rings

Let $R$ be a commutative ring with identity and let $m,k$ be nonnegative integers. Write $M_d(A)$ for polynomials over $A$ with coefficient $1$ at degree $d$ and all higher coefficients zero. For $p\in M_{m+k}(R)$ there is a universal factorization ring $U$. For every commutative $R$-algebra $S$, the $R$-algebra maps $U\to S$ correspond bijectively to ordered pairs $g\in M_m(S)$, $h\in M_k(S)$ satisfying $gh=p_S$, where $p_S$ is obtained by changing the coefficients of $p$ to $S$. The map corresponding to a pair sends the first and second universal factors to $g$ and $h$, respectively. No coprimality condition is imposed.

## Idea

A factorization is determined by the lower coefficients of its two factors. Treat these coefficients as variables and equate the coefficients of their product with those of $p$. Giving the variables values in $S$ that satisfy those equations is the same as giving a homomorphism from the quotient ring. To select coprime factorizations instead, one inverts the Jacobian in that ring.

Related reading: [Base change of $K[X]/(f)$ along a factorization of $f$ over $K'$](../tensor-product-alg-equiv-pi.md), [Hensel lifting of monic coprime factorizations](../../../valuation-rings/henselian-rings-and-hensel-s-lemma/exists-monic-coprime-factorization-of-is.md), [Simple roots and coprime factorizations as tests for Henselianity](../../../valuation-rings/henselian-local-ring-criteria/polynomial-lifting-criteria.md).

## Statements

- [Maps from the universal ring classify ordered factorizations](maps-and-factorizations.md)
- [A monic polynomial with independent coefficients](universal-monic-polynomial.md) — introduces the polynomial whose unfixed coefficients serve as parameters.
- [Algebra maps classify monic polynomials with a prescribed degree slot](monic-polynomial-parameters.md) — describes choices for one factor before imposing a product equation.
- [The coefficient map for multiplying two generic monic polynomials](multiplication-of-coefficients.md) — expresses multiplication in terms of the two coefficient families.
- [The universal factorization ring for a fixed monic polynomial](factorization-ring.md) — constructs the ring representing the pairs.
- [The two universal factors multiply to the base-changed polynomial](product-of-universal-factors.md) — checks the required product in the representing ring itself.
- [The universal factorization ring is finite as a module](finite-over-the-base.md) — describes the size of the ordinary factorization algebra as a module.
- [The Jacobian of the coefficient equations is a signed resultant](jacobian-resultant.md) — identifies the element used to impose coprimality, with its sign convention.
- [Localizing the universal factorization ring for coprime factors](coprime-factorization-ring.md) — constructs the localization for the coprime variant.
- [The localized universal factors generate the unit ideal](coprime-universal-factors.md) — checks that the universal pair now generates the unit ideal.
- [Maps from the localized ring classify coprime factor pairs](maps-and-coprime-factorizations.md) — restricts the classification to coprime factor pairs.
- [The universal coprime factorization ring is étale over the base](etale-over-the-base.md) — gives the étale property of the localized algebra.

## Sources

- Letterio Gatto and Taíse Santiago, [*Schubert Calculus on a Grassmann Algebra*](https://doi.org/10.4153/CMB-2009-023-x), *Canadian Mathematical Bulletin* 52 (2009), 200–212, §3.1 (p. 204) and Remark 3.6 (p. 206), for the ordinary universal monic factorization in their graded setting. The remark is not a source for the coprime localization or its étaleness.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: the [coefficient construction and classification of ordered pairs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L390-L449), and the [Jacobian localization and classification of coprime pairs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L531-L591).
- The Stacks Project, individual tag page of 16 December 2026, [Tag 00SQ](https://stacks.math.columbia.edu/tag/00SQ), universal coefficient map and its finiteness.
- The Stacks Project, individual tag page of 16 December 2026, [Tag 00UA](https://stacks.math.columbia.edu/tag/00UA), Jacobian of the multiplication equations and the étale locus.
- The Stacks Project, individual tag page of 16 December 2026, [Tag 0ALH](https://stacks.math.columbia.edu/tag/0ALH), proof, for the base-change construction.
