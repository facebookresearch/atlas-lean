# Removing one maximal index from a finite Witt truncation

Let $A$ be a commutative ring with identity and $S$ a finite nonempty divisor-closed set of positive integers. Choose $m\in S$ maximal for divisibility: no different member of $S$ is a multiple of $m$. Put $T=S\setminus\{m\}$. The additive groups of the Witt rings form a short exact sequence

$$0\longrightarrow W_{\{1\}}(A)\xrightarrow{V_m} W_S(A)\xrightarrow{R_T^S} W_T(A)\longrightarrow0.$$

Thus the shift into the $m$th coordinate is injective, restriction is surjective, and the image of that shift is precisely the kernel of restriction.

## Depends on


- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Kernel of a homomorphism from a group](../../../../GroupTheory/group-basics/group-homomorphism-kernel.md)
- [The image of a group homomorphism is a subgroup](../../../../GroupTheory/group-basics/homomorphism-image-subgroup.md)
- [Restriction of big Witt vectors to fewer indices](restriction.md)
- [Shifting big Witt coordinates along multiples is additive](verschiebung.md)
- [Existence and uniqueness of the functorial big Witt ring](big-witt-ring-construction.md)

## Proof depends on


- [Restriction of big Witt vectors to fewer indices](restriction.md)
- [Shifting big Witt coordinates along multiples is additive](verschiebung.md)
- [The kernel of deleting a maximal Witt index is supported at that index](maximal-index-kernel-support.md)

## Expansion

The big Witt construction and the local coordinate argument are accounted for: restriction is surjective by extending a tuple with zero at the removed index, and Verschiebung is injective with image equal to the kernel by the coordinate description. The remaining prerequisite is a general definition of a short exact sequence of abelian groups: the first homomorphism is injective, the second is surjective, and the image of the first equals the kernel of the second.

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), no. 1, 135–207, DOI `10.1007/s11511-015-0124-y`. Locators in [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3): §1, proof of Lemma 1.9, p. 11, displayed exact sequence for general coefficient rings.
