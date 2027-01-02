# Cohomological dimension under faithfully flat base change

For a [commutative ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) $A$ and a [finitely generated](../../../modules/finitely-generated-module.md) [ideal](../../../commutative-rings/ideals-and-ideal-operations/ideal.md) $I \subset A$, write $Y = V(I) \subset \operatorname{Spec}(A)$ for the Zariski-closed subset of [prime ideals](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) containing $I$, and let $R\Gamma_Y \colon D(A) \to D(A)$ denote the right adjoint to including complexes with $I$-power-torsion cohomology (every element annihilated by some power of $I$). Define the cohomological dimension $\operatorname{cd}(A, I)$ as the least integer $d \ge -1$ above which $H^i_Y(A) = H^i(R\Gamma_Y(A))$ vanishes for all $i > d$.

Given any ring homomorphism $A \to B$ and any finitely generated ideal $I \subset A$, extending $I$ to $B$ cannot raise the cohomological dimension: $\operatorname{cd}(B, IB) \le \operatorname{cd}(A, I)$. Whenever $B$ is [faithfully flat](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-module.md) over $A$, the two cohomological dimensions coincide.

## Depends on

- [Faithfully flat module](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-module.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)

## Expansion

- Prove base change for derived local cohomology along any ring homomorphism $A \to B$: for a finitely generated ideal $I \subset A$ with closed subsets $Z = V(I)$ and $Y = V(IB)$, the [derived tensor product](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md) commutes with derived torsion, $R\Gamma_Z(K) \otimes_A^{\mathbf L} B \simeq R\Gamma_Y(K \otimes_A^{\mathbf L} B)$, functorially for $K$ in the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md) $D(A)$ (The Stacks project authors, 2026, Dualizing Complexes, Tag 0ALZ).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 51.4 (Cohomological dimension), Definition 51.4.2, Lemma 51.4.1, Lemma 51.4.5.
- The Stacks Project, version a04446e (28 July 2026), Dualizing Complexes, Lemma ([Tag 0ALZ](https://stacks.math.columbia.edu/tag/0ALZ)).
