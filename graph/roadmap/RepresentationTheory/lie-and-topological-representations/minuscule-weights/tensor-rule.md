# Tensoring with a minuscule representation

Fix positive roots of a finite-dimensional simple complex Lie algebra. For a dominant integral weight $\eta$, write $V_\eta$ for its irreducible highest-weight module. Let $\lambda$ and $\nu$ be dominant integral weights, and let $\omega\ne 0$ be a dominant integral weight such that every weight of $V_\omega$ lies in the Weyl orbit of $\omega$. The multiplicity of $V_\nu$ in $V_\lambda\otimes V_\omega$ equals the multiplicity of the weight $\nu-\lambda$ in $V_\omega$. It is $1$ if $\nu-\lambda$ belongs to the Weyl orbit of $\omega$, and $0$ otherwise.

## Depends on

- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Simple Lie algebra](../../../Algebra/nonassociative-algebras/simple-lie-algebra.md)
- [Minuscule weights](minuscule-weight.md)
- [Orbit of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Tensor-product multiplicities for highest-weight modules](highest-weight-tensor-multiplicity.md)

## Proof depends on

- [Weights and multiplicities of a minuscule representation](orbit-character.md)
- [Weight-multiplicity identity for a tensor product](tensor-weight-multiplicity-identity.md)

## Expansion

The irreducible direct-sum decomposition defines the tensor-product multiplicities. The [weight-multiplicity identity for a tensor product](tensor-weight-multiplicity-identity.md) relates these summand counts to weight-space dimensions for arbitrary dominant highest weights. The remaining dependencies are the highest-weight classification, the weight-space decomposition, and the argument that reduces the tensor-product multiplicity to the single weight multiplicity at $\nu-\lambda$ when $\omega$ is minuscule.

## Sources

- C. Lecouvey, E. Lesigne and M. Peigné, [*Random Walks in Weyl Chambers and Crystals*](https://arxiv.org/pdf/1010.2341v2), §2.2, (3), p. 6, and §2.3, opening paragraph and Remark, item 1, p. 7.
- C. Lecouvey, E. Lesigne and M. Peigné, "Random walks in Weyl chambers and crystals", *Proc. London Math. Soc.* (2011), [authors' copy, arXiv:1010.2341v2](https://arxiv.org/pdf/1010.2341v2), §2.1, pp. 4–5 (a simple complex Lie algebra, its weight lattice and dominant weights; in type A they use the weight lattice of $\mathfrak{gl}_n$ for simplicity), §2.2, pp. 5–6, and §2.3, the opening paragraph, the table and Remark, item 1, p. 7: a dominant weight $\delta$ is minuscule when every weight of $V(\delta)$ lies in its Weyl orbit, and then the multiplicity of $V(\lambda)$ in $V(\mu)\otimes V(\delta)$ equals the multiplicity of the weight $\lambda-\mu$ in $V(\delta)$, which is $0$ or $1$.
