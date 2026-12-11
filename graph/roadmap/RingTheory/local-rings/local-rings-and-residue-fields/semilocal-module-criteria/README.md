# Semilocal module criteria

Localization and reduction answer different questions. Finite generation can be tested over the finitely many maximal localizations. For a finite flat module, the dimensions over the residue fields tell us when there is a single basis of the specified rank. The Chinese remainder theorem enters the basis argument by lifting residue vectors at all the maximal ideals at once (Stacks Lemma 10.78.7, proof).

## Passing to maximal localizations

- [Finite generation from the finitely many maximal localizations](finite-generation.md)
- [Finite generation detected on localized submodules](localized-submodules.md)
- [Noetherianness from the maximal localizations of a semilocal semiring](noetherianness.md)

## Lifting from residue modules

- [Simultaneous reduction of module elements at comaximal ideals](../../../commutative-rings/products-and-powers-of-ideals/simultaneous-reduction.md)
- [The kernel of simultaneous reduction on a module](../../../commutative-rings/products-and-powers-of-ideals/kernel-of-simultaneous-reduction.md)
- [Recognizing a basis of a finite flat module over a local ring](../../../modules/free-locus-and-rank-of-a-module/lifting-a-local-basis.md)
- [A common residue dimension gives a global basis over a semilocal ring](../../../modules/free-locus-and-rank-of-a-module/free-of-common-fiber-dimension.md)

## Related reading

- [Semilocal ring](https://github.com/facebookresearch/atlas-lean/blob/dcb090755ae946e85fafcb4f4b58eb670ee55f6a/graph/roadmap/RingTheory/local-rings/local-rings-and-residue-fields/semilocal-ring.md)
- [Lifting generators from the residue vector space](https://github.com/facebookresearch/atlas-lean/blob/6fc769f7f6cd18d72a7f8aa5ecf4b579ffc02d38/graph/roadmap/RingTheory/modules/nakayama-and-finite-modules/lifting-generators.md)

The semilocal finiteness hypotheses here mean *finitely many* maximal ideals; no nonemptiness is presupposed. Altman–Kleiman use the word “semilocal” only when there is at least one maximal ideal, whereas Milne’s Definition 12.8 just requires finiteness.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Definition (3.5), p. 11; Exercise (13.44) and Proposition (13.50), pp. 82–83.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Definition 12.8 and Proposition 12.9, p. 55.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 02M9](https://stacks.math.columbia.edu/tag/02M9), Lemma 10.78.7 with its lifting argument.
