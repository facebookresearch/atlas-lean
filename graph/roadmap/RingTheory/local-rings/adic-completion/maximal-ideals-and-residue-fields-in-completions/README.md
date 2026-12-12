# Maximal ideals and residue fields in completions

Completing a ring at an ideal and assuming the ring is already complete are different starting points. The first two results do not assume a local ring. For the map from a local ring to its maximal-ideal completion, finite generation of that one ideal suffices to identify the new maximal ideal and compare residue fields. The generator-count statement below assumes the ring is Noetherian.

## Starting with a maximal ideal

- [Completeness at a maximal ideal forces locality](complete-at-a-maximal-ideal.md)
- [A maximal ideal above the ideal of completion stays maximal](extending-a-maximal-ideal.md)

## The completed local ring

- [The completion of a local ring at its finitely generated maximal ideal is local](locality-of-the-completion.md)
- [The completed local ring has the extended maximal ideal](which-ideal-is-maximal.md)

## The map and its effect on the residue field

- [The map to the maximal-ideal completion reflects units](locality-of-the-map.md)
- [Completion at a finitely generated maximal ideal preserves the residue field](the-residue-map.md)

## Counting generators

- [Completion preserves the minimal number of maximal-ideal generators](number-of-generators.md)

## Related results

- [Adically complete modules](../adically-complete-module.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Isomorphism of maximal ideal power quotients of a ring and its completion](../kernels-of-evaluation-maps-out-of-adic-completio/quotient-maximal-ideal-pow-alg-equiv.md)
- [The residue field map of a local homomorphism](https://github.com/facebookresearch/atlas-lean/blob/dcb090755ae946e85fafcb4f4b58eb670ee55f6a/graph/roadmap/RingTheory/local-rings/local-rings-and-residue-fields/induced-map-of-residue-fields.md)
- [The kernel of reduction for a finitely generated ideal of definition](https://github.com/facebookresearch/atlas-lean/blob/7976a2c83bc163251c39895e26ea62bf18609d46/graph/roadmap/RingTheory/local-rings/adic-completion/functoriality-of-adic-completions/kernel-of-reduction-for-a-finitely-generated-ideal.md)
- [Every residue at a fixed level lifts to the adic completion](https://github.com/facebookresearch/atlas-lean/blob/dd4361edcc8c5157f6e089308b0b8eacee7e4219/graph/roadmap/RingTheory/local-rings/adic-completion/cauchy-representatives-for-adic-completion/projection-onto-one-quotient.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, Proposition (22.13), p. 133, for locality and the residue field after completion at a maximal ideal; Corollary (22.22)(2), p. 135, for extension of the completed ideal in the Noetherian case; and the solution of Exercise (22.14)(3), p. 234, for the generator count in a Noetherian local ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [local rings and adic completion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/LocalRing.lean#L43-L157), for the hypotheses and conclusions of the seven comparisons.
