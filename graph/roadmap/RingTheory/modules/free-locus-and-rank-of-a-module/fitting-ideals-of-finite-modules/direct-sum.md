# Fitting ideals of a direct sum

Let $M$ and $N$ be finitely generated modules over the same commutative ring $R$ with
identity. At every index $k\geq0$, the Fitting ideal of $M\oplus N$ is the following
sum of products of ideals of $R$:

$$
\operatorname{Fit}_k(M\oplus N)=
\sum_{i=0}^{k}\operatorname{Fit}_i(M)\operatorname{Fit}_{k-i}(N).
$$

At $k=0$ the sum consists of the single product of the two zeroth Fitting ideals.

## Depends on

- [Fitting ideals of a finitely generated module](fitting-ideal.md)
- [Finitely generated module](../../finitely-generated-module.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [Minor Ideal](../../../../LinearAlgebra/multilinear-algebra/coefficient-ideals-and-determinantal-ideals/minor-ideal.md)
- [Presentation independence of the ideals of shifted minors](presentation-independence.md)

## Sources

- The Stacks Project Authors, [Tag 07ZA](https://stacks.math.columbia.edu/tag/07ZA), part (2); [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L1437-L1443).
- The Stacks Project Authors, [Tag 07Z7](https://stacks.math.columbia.edu/tag/07Z7), part (4), minor ideals of a block diagonal matrix; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L1336-L1345).
