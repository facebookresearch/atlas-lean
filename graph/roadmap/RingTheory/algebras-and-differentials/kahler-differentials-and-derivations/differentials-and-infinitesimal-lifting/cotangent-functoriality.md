# Cotangent maps for commutative squares

Let $R\to A$ and $S\to B$ be maps of commutative rings, and let
$r:R\to S$ and $a:A\to B$ make the square commute. How can the square
induce a comparison

$$
\lambda_{r,a}:B\otimes_A^{\mathbf L}L_{A/R}\longrightarrow L_{B/S}
$$

in the derived category $D(B)$, where $L$ denotes the proposed
resolution-independent cotangent object?

## Expansion

1. For resolutions $P\to A$ and $Q\to B$, which lifts $u:P\to Q$ of
   the square are available? Can one use the prescription
   $b\otimes(1\otimes dx)\mapsto b\otimes d(u_n x)$ for $b\in B$ and
   $x\in P_n$ to define a chain map independent of the chosen lift up to
   homotopy? What comparison is needed for derived scalar extension?
2. Does the identity square give the unit identification? For a second
   square $(s,c):(S\to B)\to(T\to C)$, how does the map for
   $(s\circ r,c\circ a)$ compare with
   $\lambda_{s,c}\circ(C\otimes_B^{\mathbf L}\lambda_{r,a})$ after
   associating the tensor products?

## Depends on

- [Comparison of polynomial cotangent models](cotangent-model-comparison.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)
- [Maps of resolutions on pure differentials](../../../../AlgebraicGeometry/derived-algebraic-geometry/cotangent-complexes/global-stack-cotangent-models/resolution-map.md)
- [Coefficient transport on pure differentials](../coefficient-transport-for-k-hler-differentials/coefficient-map-of-ring-square-tmul-d.md)

## Proof depends on

- [Identity on differential coefficients](../coefficient-transport-for-k-hler-differentials/coefficient-map-of-ring-square-id.md)
- [Composite transport of differential coefficients](../coefficient-transport-for-k-hler-differentials/coefficient-map-of-ring-square-comp.md)
- [Maps determined by pure differentials](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-term-hom-ext.md)
- [A basis of polynomial differentials](../k-hler-differentials/basis-of-polynomial-differentials.md)
- [K-flat and K-injective models](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/unbounded-resolution-methods.md)

## Sources

- ATLAS, `MathlibExt.AlgebraicGeometry.GlobalStackCotangentModels.ResolutionMap`, for the data of a compatible lift, not its existence.
- ATLAS, `KaehlerDifferential.coefficientMapOfRingSquare_tmul_D`, `coefficientMapOfRingSquare_id` and `coefficientMapOfRingSquare_comp`, for the ordinary coefficient maps.
