# Permuting a regular sequence on a Noetherian module over a local ring

Suppose $R$ is a commutative local ring with identity and $M$ is Noetherian as an $R$-module. If a finite ordered list is regular on $M$, then every permutation of that list is also regular on $M$. It is $M$ that must be Noetherian; the ring is not separately required to be Noetherian.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (23.8), p. 140, and solution p. 237, for elements of the maximal ideal. Membership there is explicit in the exercise but not an additional hypothesis of the declaration.
- The Stacks Project, *Commutative Algebra*, [Lemma 10.68.4 (Tag 00LJ)](https://stacks.math.columbia.edu/tag/00LJ), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for a finite module over a Noetherian local ring.
- Mathlib: [IsLocalRing.isRegular_of_perm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Regular/RegularSequence.lean#L694 "IsLocalRing.isRegular_of_perm").
