# Homological mapping cone of a chain map

Let $F$ and $B$ be chain complexes of modules over a commutative ring $R$ with identity. Write $d_F,d_B$ for the differentials lowering the index by one. For a chain map $a:F\to B$, so $d_B a_i=a_{i-1}d_F$, its **mapping cone** $C$ has terms and differential

$$
C_i=B_i\oplus F_{i-1},\qquad d_C(b,f)=(d_B b+a_{i-1}(f),-d_F f).
$$

Use zero terms in negative indices for a nonnegatively indexed complex.

## Depends on

- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Homology modules of a chain complex](../../../../CategoryTheory/homological-algebra/classes-of-concrete-module-cycles/homology-of-chain-complex.md), for the chain complex convention.

## Proof depends on

None; this is a definition.

## Sources

- The Stacks Project Authors, *The Stacks Project*, [Derived Categories, Tag 014E](https://github.com/stacks/stacks-project/blob/c304430680067bbf297f5de395d173e0d2e42e3a/derived.tex#L2471-L2490), revision `c304430680067bbf297f5de395d173e0d2e42e3a`, for the cone and its two structure maps, with cochain degree $-i$ for chain degree $i$.
- Jürgen Herzog and Yukihide Takayama, [*Resolutions by mapping cones*](https://arxiv.org/pdf/math/0101081v1), arXiv:math/0101081v1 (10 January 2001), §1, paragraph after Example 1.4, p. 4, for the homological cone convention. Published in [*Homology, Homotopy and Applications* **4** (2002), no. 2, 277–294](https://doi.org/10.4310/hha.2002.v4.n2.a13) (not read; unverified).
