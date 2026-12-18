# Frobenius maps shift the big Witt ghost indices

Let $S$ be a divisor-closed set of positive integers, let $n\geq1$, and put $S/n=\{d\geq1:nd\in S\}$. There is a unique ring homomorphism

$$
F_n:W_S(A)\longrightarrow W_{S/n}(A)
$$

natural in the commutative ring $A$ with identity and satisfying $w_d(F_n(a))=w_{nd}(a)$ for all $d\in S/n$ and $a\in W_S(A)$.

## Depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformations-and-natural-isomorphisms/natural-transformation.md)

## Proof depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)
- [Torsion-free abelian group](../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)

## Expansion

The proof needs Dwork’s ghost-image criterion for the shifted sequence on the truncation set $S/n$ and injectivity of the big ghost map over the universal torsion-free polynomial ring, before specializing to $A$ (Hesselholt, §1, Lemma 1.1 and proof of Lemma 1.4, pp. 5–7).

## Sources

- L. Hesselholt, *The big de Rham–Witt complex*, *Acta Math.* **214** (2015), 135–207, DOI `10.1007/s11511-015-0124-y`, §1, the definition of $S/n$ before Lemma 1.3 and Lemma 1.4; [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), pp. 7–8, for the index shift and natural Frobenius map.
