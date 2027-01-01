# Testing differential order by annihilation with the diagonal ideal

Let $A$ be a unital subring of a nonzero commutative ring $B$, let $M,N$ be $B$-modules, and let $D:M\to N$ be $A$-linear. Give $\operatorname{Hom}_A(M,N)$ the $B\otimes_A B$-action defined by $((u\otimes v)D)(x)=uD(vx)$. If $J=\ker(B\otimes_A B\to B)$ is the multiplication kernel, then for every $n\geq0$,

$$D\in\operatorname{Diff}^{\leq n}_{B/A}(M,N)\quad\Longleftrightarrow\quad J^{n+1}D=0.$$

The right-hand side says that each element of the ideal power annihilates $D$.

## Depends on

- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Order of a differential operator between modules](order.md)

## Proof depends on

- [The diagonal quotient defining principal parts](diagonal-quotient.md)
- [Principal parts represent differential operators of bounded order](representation.md)
- [A diagonal difference acts by a commutator](diagonal-difference-commutator.md)

## Expansion

The action of one diagonal difference is the commutator with multiplication by the corresponding scalar. It remains to show that these differences generate the diagonal ideal and to relate their products of length $n+1$ to the iterated commutator test for order at most $n$.

## Related results

- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Sources

- H. Brenner, J. Jeffries and L. Núñez-Betancourt, [*Quantifying singularities with differential operators*](https://arxiv.org/pdf/1810.04476v4), *Advances in Mathematics* **358** (2019), 106843; the action preceding Lemma 2.8 and Lemma 2.8 in arXiv:1810.04476v4.
- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967), proof of Proposition 16.8.8, pp. 42–43, for the affine calculation with products of diagonal differences.
