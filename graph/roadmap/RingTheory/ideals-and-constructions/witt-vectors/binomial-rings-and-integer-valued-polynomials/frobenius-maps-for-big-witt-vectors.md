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
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)
- [Torsion-free abelian group](../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)

## Expansion

- Prove that, for the Witt vector $a=(a_m)_{m\in S}$ of variables over the polynomial ring $\mathbb Z[a_m\mid m\in S]$, the shifted sequence $(w_{nd}(a))_{d\in S/n}$ is the ghost image of a unique vector in $W_{S/n}(\mathbb Z[a_m\mid m\in S])$ (Hesselholt, 2015, §1, proof of Lemma 1.4).
- Prove that the map $F_n:W_S(A)\to W_{S/n}(A)$ obtained by specializing that vector along the ring homomorphism sending each $a_m$ to the $m$th coordinate of a Witt vector over $A$ is a ring homomorphism, natural in $A$ (stated without proof in Hesselholt, 2015, §1, proof of Lemma 1.4).
- Prove that a ring homomorphism $W_S(A)\to W_{S/n}(A)$, natural in the commutative ring $A$ with identity, with $w_d(F_n(a))=w_{nd}(a)$ for all $d\in S/n$ is unique (stated without proof in Hesselholt, 2015, §1, proof of Lemma 1.4).

## Sources

- L. Hesselholt, *The big de Rham–Witt complex*, *Acta Math.* **214** (2015), 135–207, DOI `10.1007/s11511-015-0124-y`, §1, the definition of $S/n$ before Lemma 1.3 and Lemma 1.4; [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), pp. 7–8, for the index shift and natural Frobenius map.
