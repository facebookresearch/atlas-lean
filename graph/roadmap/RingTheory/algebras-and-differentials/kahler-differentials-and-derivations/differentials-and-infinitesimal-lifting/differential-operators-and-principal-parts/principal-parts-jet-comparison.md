# First principal parts in jet coordinates

Let $A\to B$ be a unital homomorphism of commutative rings and $M$ a $B$-module. Write $I$ for the kernel of multiplication $B\otimes_A B\to B$, put $Q=(B\otimes_A B)/I^2$, and let $\mu:Q\to B$ be the induced multiplication map. Use the conormal identification $\iota:\Omega_{B/A}\to I/I^2\subseteq Q$ with $\iota(d(b))=[b\otimes1-1\otimes b]$, where brackets denote classes in $Q$. Let $s:B\to Q$ send $b$ to $[1\otimes b]$. Form $P^1_{B/A}(M)=Q\otimes_B M$ using the second factor for the right $B$-action on $Q$, and give it the left $B$-action from the first factor. There is a $B$-linear isomorphism $\Phi:P^1_{B/A}(M)\to J^1_{B/A}(M)$ given, for $q\in Q$ and $x\in M$, by

$$\Phi(q\otimes x)=\bigl(\iota^{-1}(q-s(\mu(q)))\otimes x,\,\mu(q)x\bigr).$$

In these coordinates the map $\omega\otimes x\mapsto\iota(\omega)\otimes x$, for $\omega\in\Omega_{B/A}$ and $x\in M$, is inclusion into the first summand, and the augmentation $q\otimes x\mapsto\mu(q)x$ is projection onto the second summand.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Module of Kähler differentials](../module-of-kahler-differentials.md)
- [The diagonal quotient defining principal parts](diagonal-quotient.md)
- [The left first jet module of a module](first-jet-module.md)

## Proof depends on

None.

## Sources

- H. Maakestad, "On jets, extensions and characteristic classes II", arXiv:1006.0593v7 (2011), §3, Proposition 3.9, affine comparison formula and commutative diagram, p. 11.
