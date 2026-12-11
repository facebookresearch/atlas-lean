# Identifying a faithfully acting scalar semiring with the fixed elements

Let $A$ be a commutative unital semiring and $B$ a unital $A$-algebra. A group $G$ acts on $B$ by semiring automorphisms, faithfully with fixed base $A$. Assume also that **the scalar action of $A$ on $B$ is faithful**: scalars acting identically on every $b\in B$ must be equal. Then the structure map, viewed as a map into the fixed subsemiring, is an isomorphism

$$A\;\xrightarrow{\ \sim\ }\;B^G,\qquad a\longmapsto i(a).$$

The two faithfulness assumptions concern different actions.

## Related results

- [Faithful action with the prescribed fixed base](fixed-base-action.md)
- [The fixed subring of a group action](https://github.com/facebookresearch/atlas-lean/blob/8a08c837ac28a88b42495d51418435fef368aec6/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/fixed-subring.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Corollary 3.11, p. 38, for the fixed field regarded as a subfield. The abstract base, scalar faithfulness and isomorphism with the fixed subsemiring are from the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsGaloisGroup.ringEquivFixedPoints](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Defs.lean#L128 "IsGaloisGroup.ringEquivFixedPoints").
