# The fixed field of fractions for a finite faithful action

Let $A\subseteq B$ be domains and write $K=\operatorname{Frac}(A)$ and $L=\operatorname{Frac}(B)$, identified through the compatible maps $A\to K\to L$ and $A\to B\to L$. Let $G$ act by ring automorphisms on $B$ and by field automorphisms on $L$, with the action on $L$ restricting to the given action on $B$. Assume $G$ is finite, acts faithfully on $B$, and has $B^G=A$. Then the action on $L$ is faithful and

$$L^G=K=\operatorname{Frac}(B^G).$$

Integrality is not an additional hypothesis here.

## Related results

- [Faithful action with the prescribed fixed base](fixed-base-action.md)
- [A ring is integral over the fixed subring of a finite group](https://github.com/facebookresearch/atlas-lean/blob/8a08c837ac28a88b42495d51418435fef368aec6/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/integral-over-invariants.md)
- [Passing a faithful action to fraction fields using integrality](integral-ascent.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 03B7](https://stacks.math.columbia.edu/tag/03B7), the example of the simultaneous sign change on a polynomial ring in infinitely many variables: the fraction field of its invariant ring is the invariant field. This is an example, not the general assertion.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0BRI](https://stacks.math.columbia.edu/tag/0BRI), opening of the proof, for the integrality of a ring over finite-group invariants; the pinned theorem states the faithful-action result on fraction fields.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsGaloisGroup.to_isFractionRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Basic.lean#L81 "IsGaloisGroup.to_isFractionRing").
