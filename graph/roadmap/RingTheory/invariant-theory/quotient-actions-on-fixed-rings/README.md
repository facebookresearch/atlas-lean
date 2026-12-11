# Quotient actions on fixed rings

Suppose $N$ is normal in a group $G$ of symmetries of a commutative ring $B$. An element already fixed by $N$ cannot distinguish two representatives of a coset of $N$. Normality ensures that its translates stay in $B^N$, so the remaining symmetries act there through $G/N$. In particular, $(B^N)^{G/N}=B^G$ inside $B$.

The second part asks what happens when fixed elements are represented by a structure map from a coefficient semiring. Stability of its image gives existence of lifts. For the action on the coefficients constructed below, faithfulness of the scalar representation makes each such lift unique.

## The actual fixed subring

- [Cosets act by automorphisms on the fixed subring](cosets-act-on-the-fixed-ring.md)
- [Recovering the image of the base by taking invariants in stages](taking-invariants-in-two-stages.md)

## The image of a coefficient map

- [Normality makes the coefficient image stable under the full group](stability-of-the-coefficient-image.md)
- [The image of a chosen lift of a translated coefficient](image-of-a-chosen-lift.md)

## An action on the coefficients

- [The quotient acts on a faithfully represented coefficient semiring](quotient-action-on-the-coefficient-semiring.md)
- [The quotient action agrees with a compatible action on the coefficients](agreement-with-a-compatible-action.md)

## Related results

- [The fixed subring of a group action](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/fixed-subring.md)
- [Faithful action with the prescribed fixed base](https://github.com/facebookresearch/atlas-lean/blob/25e64440bc6ad1f17f677f57724930cac0aeee1c/graph/roadmap/RingTheory/invariant-theory/faithful-actions-and-invariant-fraction-fields/fixed-base-action.md)
- [Identifying a faithfully acting scalar semiring with the fixed elements](https://github.com/facebookresearch/atlas-lean/blob/25e64440bc6ad1f17f677f57724930cac0aeee1c/graph/roadmap/RingTheory/invariant-theory/faithful-actions-and-invariant-fraction-fields/fixed-subsemiring-isomorphism.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), proof of Theorem 3.17(d), p. 40, for the quotient action and invariants of a finite Galois fixed field.
- A. Broer and J. Chuai, [*Modules of covariants in modular invariant theory*](https://arxiv.org/pdf/0709.0703v3), arXiv:0709.0703v3 (6 April 2009), proof of Lemma 2, p. 10, for taking invariants by a kernel and then by its quotient in the graded finite-group setting.
