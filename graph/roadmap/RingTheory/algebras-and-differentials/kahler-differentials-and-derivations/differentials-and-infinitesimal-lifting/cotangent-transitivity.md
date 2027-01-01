# The transitivity triangle of a tower

For arbitrary maps $R\to A\to B$ of commutative rings, how can one
construct the three arrows of the proposed transitivity triangle

$$
B\otimes_A^{\mathbf L}L_{A/R}\longrightarrow L_{B/R}
\longrightarrow L_{B/A}\xrightarrow{\partial}
(B\otimes_A^{\mathbf L}L_{A/R})[1]
$$

and test whether it is distinguished in the derived category $D(B)$?

## Expansion

1. What compatible polynomial models $P\to Q$ of $A\to B$ make
   $A\otimes_P Q$ a resolution of $B$ over $A$? When is the sequence
   of differentials for $R\to P_n\to Q_n$ still short exact after
   extending coefficients to $B$?
2. How do the maps on $dp$ for $p\in P_n$ and $dq$ for $q\in Q_n$
   compare with the square maps for $(1_R,A\to B)$ and $(R\to A,1_B)$?
   How would the sequence of complexes fix the connecting map $\partial$?
3. For a diagram to another tower $R'\to A'\to B'$, do the comparisons
   after derived extension to $B'$ commute with all three arrows,
   independently of the resolutions?

## Depends on

- [Cotangent maps for commutative squares](cotangent-functoriality.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)
- [The derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)

## Proof depends on

- [The distinguished triangle of a short exact sequence](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/short-exact-sequences-give-distinguished-triangl/the-distinguished-triangle-of-a-short-exact-sequ.md)
- [A basis of polynomial differentials](../k-hler-differentials/basis-of-polynomial-differentials.md)
- [Differentials with coefficients in a pushout](../extended-differentials-in-an-algebra-pushout/coefficient-pushout-equiv.md)
- [K-flat and K-injective models](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/unbounded-resolution-methods.md)
- [Exactness of the ordinary differential sequence](../k-hler-differentials/tower-sequence-exact-at-the-middle.md)
- [Surjectivity onto relative differentials](../k-hler-differentials/tower-sequence-surjectivity.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `KaehlerDifferential.exact_mapBaseChange_map`, for middle exactness in the ordinary tower sequence.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `DerivedCategory.triangleOfSES_distinguished`, for the triangle once a short exact sequence of complexes is given.
