# The big Witt ring determined by its ghost polynomials

Fix a [truncation set](big-witt-vectors-and-ghost-components.md) $S$, a set of positive integers containing every positive divisor of each of its elements. For each commutative ring $A$ with identity, consider the set $A^S$ of [big Witt vectors](big-witt-vectors-and-ghost-components.md) with its ghost map $a \mapsto (w_n(a))_{n \in S}$, where

$$
w_n(a)=\sum_{e\mid n}e\,a_e^{n/e}\qquad(n\in S),
$$

and let ring homomorphisms $A \to B$ act on these vectors coordinate by coordinate. There is exactly one way to put a ring structure on $A^S$ for every such $A$ so that each ghost map is a ring homomorphism into $A^S$ with componentwise addition and multiplication, and so that the coordinatewise action of every ring homomorphism $A \to B$ is a ring homomorphism. The resulting ring is written $W_S(A)$; when $S$ is the set of all positive integers it is the big Witt ring $W(A)$.

## Depends on

- [Big Witt vectors and their ghost components](big-witt-vectors-and-ghost-components.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Functor](../../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

- [Dwork congruences characterize big Witt ghost sequences](dwork-criterion-for-big-witt-ghosts.md)
- [Big Witt ghosts determine the vector over a torsion-free ring](big-witt-ghost-injectivity.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Torsion-free abelian group](../../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Natural transformation](../../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Related results

- [Ghost data compatible with a Frobenius lift come from a Witt vector](../exists-forall-ghost-component-eq-of-sub.md)

## Sources

- L. Hesselholt, *The big de Rham–Witt complex*, *Acta Math.* **214** (2015), 135–207, DOI `10.1007/s11511-015-0124-y` (not read; unverified); read in [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3): §1, Proposition 1.2 and its proof, with Lemma 1.1, pp. 5–7, for the truncation sets, the ghost map and the unique natural ring structure.
