# Order of a differential operator between modules

Fix a unital homomorphism $A\to B$ of commutative rings and two $B$-modules $M,N$. For an $A$-linear map $D:M\to N$ and $b\in B$, write $[D,b]\,(x)=D(bx)-bD(x)$. A differential operator of **order at most zero** is a $B$-linear map. For $n\geq1$, an $A$-linear map has **order at most $n$** if $[D,b]$ has order at most $n-1$ for every $b\in B$. The notation $\operatorname{Diff}^{\leq n}_{B/A}(M,N)$ denotes maps satisfying this bound; it does not assert that $n$ is their least possible order.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Restriction of scalars along a ring map](../../../../../Algebra/not-yet-classified/tensor-restriction/restrict-module.md) for both $M$ and $N$
- [Linear map](../../../../../Algebra/modules/linear-map.md)

## Proof depends on

None; this is a definition.

## Related results

- [Linear maps out of an extension of scalars](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/extension-of-scalars.md)

## Sources

- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967), §§16.8.1–2 and Proposition 16.8.8(a)–(b), pp. 39–40, 42–43, in the affine case.
- H. Brenner, J. Jeffries and L. Núñez-Betancourt, [*Quantifying singularities with differential operators*](https://arxiv.org/pdf/1810.04476v1), arXiv:1810.04476v1, Definition 2.2 and the module version following it, p. 6, for a unital subring inclusion and nonzero rings.
