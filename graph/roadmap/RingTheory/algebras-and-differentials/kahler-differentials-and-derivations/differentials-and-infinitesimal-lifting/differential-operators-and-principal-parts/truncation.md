# Truncating principal parts preserves universal values

Let $A\to B$ be a map of commutative rings with identity and $M$ a $B$-module. For $0\leq m\leq n$ the canonical truncation $P^n_{B/A}(M)\to P^m_{B/A}(M)$ respects both scalar actions and carries $j^n_M(x)$ to $j^m_M(x)$ for every $x\in M$. These maps form an inverse system as the order varies: truncating first to an intermediate order and then to $m$ gives the same map as direct truncation to $m$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [The diagonal quotient defining principal parts](diagonal-quotient.md)
- [Transition maps between module quotients by ideal powers](ideal-power-transitions.md)

## Proof depends on

- [The diagonal quotient defining principal parts](diagonal-quotient.md)
- [Transition maps between module quotients by ideal powers](ideal-power-transitions.md)
- [Composition of quotient maps for nested submodules](quotient-map-composition.md)

## Expansion

The remaining input is the diagonal quotient for the powers $J^{n+1}$ and
$J^{m+1}$ of the kernel $J$ of multiplication $B\otimes_A B\to B$, with the
two actions of $b\in B$ through $b\otimes 1$ and $1\otimes b$ on each quotient.

## Related results

- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Sources

- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967), §16.7.7, p. 38, the transition maps, their compatibility diagram and inverse system; §16.8.2, p. 40, for the affine description.
