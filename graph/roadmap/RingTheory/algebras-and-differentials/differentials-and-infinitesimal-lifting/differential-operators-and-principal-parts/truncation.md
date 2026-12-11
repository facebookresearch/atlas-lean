# Truncating principal parts preserves universal values

Let $A\to B$ be a map of commutative rings with identity and $M$ a $B$-module. For $0\leq m\leq n$ the canonical truncation $P^n_{B/A}(M)\to P^m_{B/A}(M)$ respects both scalar actions and carries $j^n_M(x)$ to $j^m_M(x)$ for every $x\in M$. These maps form an inverse system as the order varies: truncating first to an intermediate order and then to $m$ gives the same map as direct truncation to $m$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [The diagonal quotient defining principal parts](diagonal-quotient.md)

## Proof depends on

- [The diagonal quotient defining principal parts](diagonal-quotient.md)

## Expansion

The remaining inputs are the transition maps of quotients by descending ideal powers and their compatibility with the two actions.

## Related results

- [The universal property of the tensor product of modules](https://github.com/facebookresearch/atlas-lean/blob/439746485007683c674b388df748a751d5bb6704/graph/roadmap/LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Sources

- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967), §16.7.7, p. 38, the transition maps, their compatibility diagram and inverse system; §16.8.2, p. 40, for the affine description.
