# Big Witt ghosts determine the vector over a torsion-free ring

Let $T$ be a divisor-closed subset of the positive integers, possibly empty, and let $A$ be a commutative ring with identity whose additive group is torsion-free. The ghost map $w:W_T(A)\to A^T$ is injective: if $a,b\in W_T(A)$ satisfy $w_m(a)=w_m(b)$ for every $m\in T$, then $a=b$.

## Depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Torsion-free abelian group](../../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)

## Proof depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)
- [Torsion-free abelian group](../../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)

## Proof outline

Proceed by induction in increasing order of the positive index $m$. For $m\in T$, the terms indexed by proper divisors of $m$ in the two ghost polynomials agree by induction. The remaining equality is $m(a_m-b_m)=0$, so torsion-freeness gives $a_m=b_m$. The argument applies to infinite $T$ because each step uses only smaller indices.

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), 135–207, [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), §1, ghost polynomial formula on p. 6 and torsion-free injectivity in the proofs of Lemmas 1.3 and 1.4 on p. 8 of the linked version.
