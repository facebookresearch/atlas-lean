# Grothendieck's vanishing theorem

Let $R$ be a Noetherian ring, $I \subseteq R$ an ideal and $M$ a finitely generated $R$-module.
Then $H^i_I(M) = 0$ for every $i > \dim \operatorname{Supp}(M)$. In particular the local
cohomology of every finitely generated module vanishes above $\dim R$.

This is the special case of Stacks Lemma 51.4.7 for a Noetherian ring: that lemma is stated for a
finitely generated ideal of an arbitrary ring and cohomology with support in $V(I)$, which over a
Noetherian ring is $H^i_I$ by Stacks Lemma 47.10.1.

## Expansion

Proof inputs:
- Prove the steps of the proof of Stacks Lemma 51.4.7: localization of cohomological dimension, comparison with cohomology on the open complement, the identification of the support of a finitely generated module with the spectrum of the quotient by its annihilator, and invariance of cohomology with support under restriction of scalars.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Local cohomology of a module](local-cohomology.md)
- [Support of a module](../../../modules/module-support.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)

## Proof depends on

- [Grothendieck's vanishing theorem for sheaf cohomology](grothendieck-vanishing-sheaf-cohomology.md)
- [Local cohomology and cohomology with support over a Noetherian ring](local-cohomology-support-comparison.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 51.4 (Cohomological dimension), Lemma 51.4.7, <https://stacks.math.columbia.edu/tag/0DX6>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.10 (Local cohomology for Noetherian rings), Lemma 47.10.1,
  <https://stacks.math.columbia.edu/tag/0BJD>.
