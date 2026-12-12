# A flat local homomorphism of local rings is faithfully flat

Let $A\to B$ be a unital homomorphism between commutative local rings, with maximal ideals $\mathfrak m_A$ and $\mathfrak m_B$. Assume the map is local, so that the image of $\mathfrak m_A$ lies in $\mathfrak m_B$, and assume $B$ is flat as an $A$-module through this map.

Then $B$ is faithfully flat over $A$: extension of scalars $B\otimes_A -$ is an exact functor that distinguishes distinct $A$-linear maps. The algebra need not be finite over $A$, and neither ring is assumed Noetherian.

## Related results

- [Testing faithful flatness over the source for a finite module over the target](finite-module-over-the-target.md), for a finite module over the target, which need not be finite over the source.
- [Faithfully flat module](https://github.com/facebookresearch/atlas-lean/blob/1768ef0e0a29c734ce2f5eb7e77e7801e43bab38/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/faithfully-flat-module.md)
- [Detecting finite generation of a module after extending scalars](https://github.com/facebookresearch/atlas-lean/blob/da33d4b9c3cc697b113a7ed9e59c3cd7e567df71/graph/roadmap/RingTheory/modules/nakayama-and-finite-modules/faithfully-flat-descent-of-finiteness/module-generators.md), for descent of finite generation in the presence of faithful flatness.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (10.19), p. 62, final assertion, and solution p. 193: the algebra case takes the target ring as a module over itself.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.FaithfullyFlat.of_flat_of_isLocalHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Algebra.lean#L60 "Module.FaithfullyFlat.of_flat_of_isLocalHom").
