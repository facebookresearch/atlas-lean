# Grothendieck's vanishing theorem

Let $R$ be a Noetherian ring, $I \subseteq R$ an ideal and $M$ a finitely generated $R$-module.
Then $H^i_I(M) = 0$ for every $i > \dim \operatorname{Supp}(M)$. In particular the local
cohomology of every finitely generated module vanishes above $\dim R$.

This is the special case of Stacks Lemma 51.4.7 for a Noetherian ring: that lemma is stated for a
finitely generated ideal of an arbitrary ring and cohomology with support in $V(I)$, which over a
Noetherian ring is $H^i_I$ by Stacks Lemma 47.10.1.

## Expansion

Establish the steps in the proof of Stacks Lemma 51.4.7 concerning localization of
cohomological dimension, comparison with cohomology on the open complement, the
identification of the [support](../../../modules/module-support.md) of a
[finitely generated module](../../../modules/finitely-generated-module.md) with the
spectrum of the quotient by its annihilator, and invariance of cohomology with support
under restriction of scalars.

Complete the proof steps specified for
[Grothendieck's vanishing theorem for sheaf cohomology](grothendieck-vanishing-sheaf-cohomology.md)
and [local cohomology and cohomology with support over a Noetherian ring](local-cohomology-support-comparison.md),
including the induction on dimension, the cited sheaf-cohomology results, and the formal
argument omitted in Stacks Lemma 47.10.1.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Local cohomology of a module](local-cohomology.md)
- [Support of a module](../../../modules/module-support.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)

## Proof depends on

- [Grothendieck's vanishing theorem for sheaf cohomology](grothendieck-vanishing-sheaf-cohomology.md)
- [Local cohomology and cohomology with support over a Noetherian ring](local-cohomology-support-comparison.md)
- Localization of cohomological dimension and its comparison with cohomology on the open complement (Local Cohomology, proof of Stacks Lemma 51.4.7).
- Identification of the support of a finite module with the spectrum of the quotient by its annihilator (Algebra, cited in the proof of Stacks Lemma 51.4.7).
- Invariance of cohomology with support under restriction of scalars (Dualizing Complexes, cited in the proof of Stacks Lemma 51.4.7).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 51.4 (Cohomological dimension), Lemma 51.4.7, <https://stacks.math.columbia.edu/tag/0DX6>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.10 (Local cohomology for Noetherian rings), Lemma 47.10.1,
  <https://stacks.math.columbia.edu/tag/0BJD>.
