# A finite faithful action on a domain gives all automorphisms over the fixed base

Let $A$ be a commutative ring with identity, $B$ a commutative integral domain with an $A$-algebra structure, and $G$ a finite group acting on $B$ by ring automorphisms. Assume this action is faithful with fixed base $A$, in the sense that it commutes with the scalars and the fixed elements form the image of $A$. Then

$$G\;\xrightarrow{\ \sim\ }\;\operatorname{Aut}_{A\text{-alg}}(B),\qquad g\longmapsto (b\longmapsto g(b))$$

is a group isomorphism. The base map is not required to embed $A$ as a subring of $B$.

## Related results

- [Faithful action with the prescribed fixed base](fixed-base-action.md)
- [Identifying a faithfully acting scalar semiring with the fixed elements](fixed-subsemiring-isomorphism.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Corollary 3.11, p. 38, for the case where the domain is a field and the base is its fixed field. The pinned algebra-automorphism statement also allows a domain that is not a field and a noninjective base map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsGaloisGroup.mulEquivAlgEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Basic.lean#L136 "IsGaloisGroup.mulEquivAlgEquiv").
