# Finite truncations of p-typical Witt vectors

The length-$n$ truncation of a $p$-typical Witt vector records its first $n$ Witt coordinates, starting with index zero. These finite rings fit together by forgetting the last coordinates. The infinite Witt ring can be recovered from the compatible data at all lengths; the last article states this as a universal property of homomorphisms.

## Finite rings and their projections

- [The coordinates of a finite Witt vector](coordinates-at-finite-length.md)
- [The ring structure on a finite Witt vector](finite-witt-ring.md)
- [Every finite Witt vector lifts to an infinite Witt vector](projection-onto-finite-length.md)
- [The kernel of truncation is detected by the first Witt coordinates](kernel-at-finite-length.md)

## The inverse system

- [Shortening a finite Witt vector is surjective](shortening-a-truncation.md)
- [Composing two Witt truncations gives the direct truncation](composition-of-transition-maps.md)
- [The truncation kernels have zero intersection](intersection-of-truncation-kernels.md)
- [Compatible maps into the finite Witt rings determine a unique map](compatible-maps-into-the-tower.md)

## Related results

- [Restriction of big Witt vectors to fewer indices](https://github.com/facebookresearch/atlas-lean/blob/d4440e4a2e09701cea536557fc8198bc4063c02d/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/big-witt-vectors/restriction.md) treats restriction for general divisor-closed sets instead of lengths in a fixed prime-typical tower.
- [The precision of a Teichmüller partial sum](https://github.com/facebookresearch/atlas-lean/blob/2ac6d077dba360e3d7e01e78fd91c359cd15ecb6/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/teichm-ller-lifts-and-expansions/precision-of-a-partial-sum.md) concerns approximation by representatives over a perfect characteristic-$p$ ring; the truncation tower here requires neither assumption.
- [Ghost components determine Witt vector coefficients](../coeff-eq-coeff-of-forall-ghost-component.md) concerns ghost components rather than coordinate truncation.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Example 2.3(ii) and Definition 2.4, p. 5, Remark 2.9(4), p. 6, and Notation 4.1, p. 12, for the positive-length prime-power index sets and the inverse limit as rings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the finite ring structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L265-L273) and [the compatible-family bijection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L464-L474), including length zero and a unital semiring as source of the homomorphisms.
