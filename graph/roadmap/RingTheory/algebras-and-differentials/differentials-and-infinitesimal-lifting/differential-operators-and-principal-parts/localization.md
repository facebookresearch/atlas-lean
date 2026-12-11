# Localizing the algebra of principal parts

Suppose $A$ is a unital subring of a nonzero commutative ring $B$ and $W\subset B$ is a multiplicatively closed set. Set $S=W^{-1}B$ and $A'=(W\cap A)^{-1}A$. For each $n\geq0$ there are natural identifications

$$W^{-1}P^n_{B/A}(B)\;\simeq\;P^n_{S/A}(S)\;\simeq\;P^n_{S/A'}(S).$$

The localization on the left uses multiplication by the first copy of $B$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [The diagonal quotient defining principal parts](diagonal-quotient.md)

## Proof depends on

- [The diagonal quotient defining principal parts](diagonal-quotient.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)

## Expansion

The key missing input is inversion in a ring modulo a nilpotent difference: inverting the first copy of a denominator suffices to invert its second copy in the truncated diagonal algebra.

## Related results

- [The universal property of the tensor product of modules](https://github.com/facebookresearch/atlas-lean/blob/439746485007683c674b388df748a751d5bb6704/graph/roadmap/LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Sources

- H. Brenner, J. Jeffries and L. Núñez-Betancourt, [*Quantifying singularities with differential operators*](https://arxiv.org/pdf/1810.04476v1), arXiv:1810.04476v1, Proposition 2.15 and proof, p. 9, the displayed specialization to ordinary principal parts.
