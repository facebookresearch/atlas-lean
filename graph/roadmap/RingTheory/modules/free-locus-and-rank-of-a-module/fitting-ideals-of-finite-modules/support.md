# The zeroth Fitting ideal cuts out the support

Let $M$ be a finitely generated module over a commutative ring $R$ with identity.
At each prime ideal $\mathfrak p$ of $R$,

$$
M_{\mathfrak p}\ne0\quad\Longleftrightarrow\quad
\operatorname{Fit}_0(M)\subseteq\mathfrak p.
$$

Equivalently, the support of $M$ is $V(\operatorname{Fit}_0(M))$, the set of primes
containing its zeroth Fitting ideal.

## Depends on

- [Fitting ideals of a finitely generated module](fitting-ideal.md)
- [Support of a module](../../module-support.md)
- [Finitely generated module](../../finitely-generated-module.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)

## Proof depends on

- [Nakayama's lemma for finitely generated submodules](../../../local-rings/nakayama-lemma.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Minor Ideal](../../../../LinearAlgebra/multilinear-algebra/coefficient-ideals-and-determinantal-ideals/minor-ideal.md)
- [Extending a linearly independent set within a larger set](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-linear-indep-on-extension.md)
- [A linearly independent family is no larger than a finite spanning set](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)
- [A matrix of rank k has an invertible k × k submatrix](../../../../LinearAlgebra/matrix-algebra/rank-of-block-matrices-and-the-fixed-rank-locus/exists-is-unit-det-submatrix-of-rank-eq.md)

## Sources

- The Stacks Project Authors, [Tag 07ZA](https://stacks.math.columbia.edu/tag/07ZA), part (7) and its proof by reduction to the residue field; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L1448-L1505).
- The Stacks Project Authors, [Tag 00L1](https://stacks.math.columbia.edu/tag/00L1), definition of support; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L9314-L9326).
