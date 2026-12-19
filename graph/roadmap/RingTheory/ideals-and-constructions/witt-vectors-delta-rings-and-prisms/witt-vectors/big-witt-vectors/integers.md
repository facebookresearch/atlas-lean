# Invertible and regular integers in a big Witt ring

Let $S$ be a divisor-closed set of positive integers, let $A$ be a commutative ring with identity, and fix $m\in\mathbb Z$. Consider the images of $m$ under the unital maps from $\mathbb Z$ into $A$ and into $W_S(A)$.

- If $m\cdot1_A$ is a unit, then $m\cdot1_{W_S(A)}$ is a unit.
- If multiplication by $m\cdot1_A$ on $A$ is injective, then multiplication by $m\cdot1_{W_S(A)}$ on $W_S(A)$ is injective.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Non-zero-divisor](../../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-non-zero-divisor.md)

## Proof depends on

- [Removing one maximal index from a finite Witt truncation](single-coordinate-kernel.md)
- [Restriction of big Witt vectors to fewer indices](restriction.md), for the passage from finite truncation sets to $S$
- [A big Witt ring is the inverse limit of its finite truncations](finite-truncation-inverse-limit.md): The inverse-limit description reduces the proof to finite divisor-closed subsets of $S$. For finite $S$, the remaining step is to use the exact sequence for removing a maximal index and compare multiplication by $m$ on the kernel and the smaller truncation.

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), no. 1, 135–207, DOI `10.1007/s11511-015-0124-y`. Locators in [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3): §1, Lemma 1.9 and its proof, p. 11.
