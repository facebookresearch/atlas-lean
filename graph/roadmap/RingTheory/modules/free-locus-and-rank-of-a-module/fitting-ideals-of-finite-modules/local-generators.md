# Fitting ideals detect local generator counts

Let $M$ be a finitely generated module over a commutative ring $R$ with identity.
Fix a prime ideal $\mathfrak p$ and a nonnegative integer $k$. Write
$\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak p R_{\mathfrak p}$ for the residue
field. The following conditions are equivalent:

1. Some element of $\operatorname{Fit}_k(M)$ lies outside $\mathfrak p$.
2. The $\kappa(\mathfrak p)$-vector space $M\otimes_R\kappa(\mathfrak p)$ has dimension at most $k$.
3. At most $k$ elements generate $M_{\mathfrak p}$ as an $R_{\mathfrak p}$-module.
4. For some $f\in R\setminus\mathfrak p$, at most $k$ elements generate $M_f$ over $R_f$, where the subscript $f$ denotes localization by inverting $f$.

## Depends on

- [Fitting ideals of a finitely generated module](fitting-ideal.md)
- [Finitely generated module](../../finitely-generated-module.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Tensor products and extension of scalars](../../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/README.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [Nakayama's lemma for maps onto a finite module](../../../local-rings/nakayama-surjectivity-criterion.md)
- [Fitting ideals commute with extension of scalars](base-change.md)
- [Fitting ideals of a finite free module](free-module.md)

## Sources

- The Stacks Project Authors, [Tag 07ZC](https://stacks.math.columbia.edu/tag/07ZC), the four local generator tests; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L1523-L1546).
- The Stacks Project Authors, [Tag 00DV](https://stacks.math.columbia.edu/tag/00DV), Nakayama’s lemma, generator and localization forms used in the proof; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L3616-L3665).
