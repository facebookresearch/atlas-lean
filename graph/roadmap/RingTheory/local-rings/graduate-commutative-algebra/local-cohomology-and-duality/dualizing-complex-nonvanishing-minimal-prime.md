# Nonvanishing of a normalized dualizing complex at a minimal prime

Fix a [Noetherian](../../../noetherian-and-artinian-rings/noetherian-ring.md) [local ring](../../local-rings-and-residue-fields/local-ring.md) $(A, \mathfrak m, \kappa)$ with [residue field](../../local-rings-and-residue-fields/residue-field-local-ring.md) $\kappa$ and [normalized dualizing complex](dualizing-complex.md) $\omega_A^\bullet$. For any [prime ideal](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) $\mathfrak p$ of $A$ minimal under inclusion, put $e =$ [$\dim$](../../krull-dimension/krull-dimension.md)$(A/\mathfrak p)$. Then the [localized](../../../../Algebra/modules/module-localization.md) cohomology module $H^i(\omega_A^\bullet)_{\mathfrak p}$ is nonvanishing for an integer $i$ precisely when $i = -e$.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)
- [Support of a module](../../../modules/module-support.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Expansion

- Define the derived hom $R\operatorname{Hom}_A(K, L)$ of objects of $D(A)$ as the complex $\operatorname{Hom}^\bullet(K, I^\bullet)$ for a K-injective complex $I^\bullet$ quasi-isomorphic to $L$ (The Stacks project authors, 2026, More on Algebra, Section 15.75, Tag 0A5W).
- Define $\operatorname{Ext}^i_A(M, \omega_A^\bullet) = \operatorname{Hom}_{D(A)}(M, \omega_A^\bullet[i])$, which equals $H^i(R\operatorname{Hom}_A(M, \omega_A^\bullet))$ (The Stacks project authors, 2026, Derived Categories, Tag 06XQ, and More on Algebra, Section 15.75, Tag 0A5W).
- Prove flat base change for derived Hom in the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md) $D(R)$: when $R \to R'$ is a flat ring homomorphism, $K \in D(R)$ is pseudo-coherent, and $M \in D^+(R)$, the canonical comparison arrow $R\operatorname{Hom}_R(K, M) \otimes_R^{\mathbf L} R' \to R\operatorname{Hom}_{R'}(K \otimes_R^{\mathbf L} R', M \otimes_R^{\mathbf L} R')$ (using the [derived tensor product](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)) is an isomorphism (The Stacks project authors, 2026, More on Algebra, Tag 0A6A).
- Prove that normalized dualizing complexes descend along surjections of Noetherian local rings: when $(A, \mathfrak m, \kappa)$ carries a normalized dualizing complex $\omega_A^\bullet$ and $B$ is a quotient ring of $A$, applying $R\operatorname{Hom}_A(B, -)$ to $\omega_A^\bullet$ gives a normalized dualizing complex of $B$ (The Stacks project authors, 2026, Dualizing Complexes, Tag 0A7N).
- Prove that for a Noetherian local ring with normalized dualizing complex $\omega_A^\bullet$ and a [finitely generated module](../../../modules/finitely-generated-module.md) $M$ with $d = \dim(\operatorname{Supp}(M))$, a nonzero $\operatorname{Ext}^i_A(M, \omega_A^\bullet)$ has $i \in \{-d, \ldots, 0\}$ and [support](../../../modules/module-support.md) of dimension at most $-i$ (The Stacks project authors, 2026, Dualizing Complexes, Tag 0A7U, parts (1) and (2)).
- Prove that localizing a dualizing complex $\omega_A^\bullet$ of a Noetherian ring $A$ at any multiplicative subset $S \subset A$ yields a dualizing complex $\omega_A^\bullet \otimes_A S^{-1}A$ for the localized ring $S^{-1}A$ (The Stacks project authors, 2026, Dualizing Complexes, Tag 0A7G).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Chapter 47 (Dualizing Complexes), Section 47.16, Lemma 47.16.11.
- The Stacks Project, version a04446e (28 July 2026), Derived Categories, Definition ([Tag 06XQ](https://stacks.math.columbia.edu/tag/06XQ)); More on Algebra, Section 15.75 ([Tag 0A5W](https://stacks.math.columbia.edu/tag/0A5W)) and Lemma ([Tag 0A6A](https://stacks.math.columbia.edu/tag/0A6A)); Dualizing Complexes, Lemmas ([Tag 0A7N](https://stacks.math.columbia.edu/tag/0A7N)), ([Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)), and ([Tag 0A7G](https://stacks.math.columbia.edu/tag/0A7G)).
