# Faithful flatness along a local homomorphism

Let $A\to B$ be a local homomorphism of commutative local rings with identity. For a finitely generated $B$-module that is flat over $A$, nonvanishing is enough for faithful flatness over $A$. Taking the module to be $B$ gives the corresponding test for the local ring map itself.

- [Testing faithful flatness over the source for a finite module over the target](finite-module-over-the-target.md)
- [A flat local homomorphism of local rings is faithfully flat](flat-local-ring-map.md)

## Related results

- [Local Nakayama: vanishing over the residue field](../local-nakayama.md)
- [Faithfully flat module](https://github.com/facebookresearch/atlas-lean/blob/1768ef0e0a29c734ce2f5eb7e77e7801e43bab38/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/faithfully-flat-module.md)
- [A faithfully flat tensor factor reflects exactness](https://github.com/facebookresearch/atlas-lean/blob/daf86fa32d38215cbf0b4c9e13e3a06bffb654d2/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/faithfully-flat-detection-and-descent/exactness-before-tensoring.md)
- [Detecting finite generation of a module after extending scalars](https://github.com/facebookresearch/atlas-lean/blob/da33d4b9c3cc697b113a7ed9e59c3cd7e567df71/graph/roadmap/RingTheory/modules/nakayama-and-finite-modules/faithfully-flat-descent-of-finiteness/module-generators.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (10.19), p. 62, with solution p. 193.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [the algebra case](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Algebra.lean#L60).
