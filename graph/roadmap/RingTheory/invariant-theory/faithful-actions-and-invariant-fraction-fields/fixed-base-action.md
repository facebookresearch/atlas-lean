# Faithful action with the prescribed fixed base

Let $A$ be a commutative unital semiring, $B$ a unital $A$-algebra (not necessarily commutative), and $G$ a group acting on $B$ by unital semiring automorphisms. Write $i:A\to B$ for the structure map. We say the action is **faithful with fixed base $A$** if:

1. Two group elements inducing the same map $B\to B$ are equal.
2. Each $g\in G$ commutes with scalar multiplication: $g(a\cdot b)=a\cdot g(b)$ for $a\in A$, $b\in B$.
3. For every $b\in B$ fixed by all of $G$, there exists $a\in A$ with $i(a)=b$.

The fixed elements thus form the *image* of the base map. The condition does not by itself require that $i$ be injective, or that $G$ be finite.

## Related results

- [The fixed subring of a group action](https://github.com/facebookresearch/atlas-lean/blob/8a08c837ac28a88b42495d51418435fef368aec6/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/fixed-subring.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Corollary 3.11, p. 38, for the classical case of a field with a finite group of automorphisms and its fixed field. The semiring predicate, including potentially noninjective base maps, is the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsGaloisGroup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Defs.lean#L53 "IsGaloisGroup").
