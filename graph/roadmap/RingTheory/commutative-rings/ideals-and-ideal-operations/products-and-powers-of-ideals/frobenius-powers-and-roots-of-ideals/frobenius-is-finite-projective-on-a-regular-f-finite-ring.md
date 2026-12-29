# The Frobenius map of a regular $F$-finite ring is finite projective

Let $R$ be a [regular](bracket-power.md) [$F$-finite](f-finite.md) ring of prime characteristic $p$, and let $q = p^e$ with $e \ge 1$. Let $R_e$ be the additive group of $R$ with the $R$-module structure $r \cdot x = r^q x$, that is, $R$ as a module over itself through the [iterated Frobenius map](iterated-frobenius.md) $F^e$. Then $R_e$ is a finitely generated projective $R$-module. In particular it is flat.

## Depends on

- [Frobenius power of an ideal](bracket-power.md), for regular rings that need not be local
- [An $F$-finite ring](f-finite.md)
- [Iterated Frobenius map](iterated-frobenius.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)

## Proof depends on

- [Freeness from a weakly regular sequence generating the maximal ideal](../../../../modules/free-of-regular-sequence/free-of-is-weakly-regular-of-span-eq-max.md), for the local case
- [Permuting a regular sequence on a Noetherian module over a local ring](../../../../local-rings/graduate-commutative-algebra/regular-sequences-and-base-change/permuting-a-regular-sequence-over-a-local-ring.md), for powers of the elements of a regular sequence
- [Every regular local ring is Cohen-Macaulay](../../../../local-rings/regular-local-rings/regular-local-cohen-macaulay.md)
- [A finitely presented flat module is projective](../../../../modules/finitely-presented-flat-modules-are-projective.md)

## Expansion

A good expansion localizes at a prime ideal, and shows that the $q$th powers of a regular system of parameters form a regular sequence.

## Related topics

- [A regular $F$-finite local ring is free over its $q$th powers](local-frobenius-free.md): the local case, over the subring of $q$th powers

## Sources

- E. Kunz, *Characterization of regular local rings in characteristic p*, Amer. J. Math. 91 (1969), as cited in M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, arXiv:math/0607660v2, <https://arxiv.org/abs/math/0607660v2>, §2, standing notation, p. 3 (not read; unverified), for the flatness.

The proof is derived here.
