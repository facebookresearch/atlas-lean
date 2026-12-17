# The big Witt ring determined by its ghost polynomials

Fix a subset $S$ of the positive integers closed under taking positive divisors. For a commutative ring $A$ with identity, use $A^S$ as the set of Witt coordinates, with maps of coefficient rings acting coordinate by coordinate. There is exactly one functorial choice of ring structures $W_S(A)$ on these sets for which the ghost map to the componentwise ring $A^S$ is a natural ring homomorphism. Its $m$th component is

$$
w_m(a)=\sum_{d\mid m}d\,a_d^{m/d}\qquad(m\in S).
$$

The untruncated big Witt ring $W(A)$ uses all positive integers for $S$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformations-and-natural-isomorphisms/natural-transformation.md)

## Proof depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Torsion-free abelian group](../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformations-and-natural-isomorphisms/natural-transformation.md)

## Expansion

The proof needs Dwork’s ghost-image criterion on a divisor-closed set, using a Frobenius lift at each prime, and injectivity of the big ghost map over a torsion-free coefficient ring; these are applied to the universal integer polynomial ring (Hesselholt, §1, Lemma 1.1 and proof of Proposition 1.2, pp. 5–6).

## Related results

- [Ghost data compatible with a Frobenius lift come from a Witt vector](../exists-forall-ghost-component-eq-of-sub.md)

## Sources

- L. Hesselholt, *The big de Rham–Witt complex*, *Acta Math.* **214** (2015), 135–207, DOI `10.1007/s11511-015-0124-y`, §1, Lemma 1.1 and Proposition 1.2; [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), pp. 5–7, for the truncation set, ghost map and unique natural ring operations.
