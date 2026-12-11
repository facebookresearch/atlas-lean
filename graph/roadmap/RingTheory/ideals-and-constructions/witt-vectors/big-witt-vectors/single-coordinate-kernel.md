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

## Proof depends on

- [Restriction of big Witt vectors to fewer indices](restriction.md)
- [Shifting big Witt coordinates along multiples is additive](verschiebung.md)

## Expansion

A local prerequisite is the short exact sequence of abelian groups, in addition to the big Witt construction.

## Related results

- [The big Witt ring determined by its ghost polynomials](https://github.com/facebookresearch/atlas-lean/blob/671d2a87932e902d49d399a99905116451732395/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)

## Sources

- Lars Hesselholt, [*The big de Rham-Witt complex*](https://arxiv.org/pdf/1006.3125v1), arXiv:1006.3125v1 (2010), §1, proof of Lemma 1.9, p. 9, displayed exact sequence (for general coefficient rings).
