# Fitting ideals of a finitely generated module

Let $R$ be a commutative ring with identity and $M$ a finitely generated $R$-module.
Choose an exact sequence

$$
R^{(J)}\xrightarrow{A}R^n\longrightarrow M\longrightarrow0,
$$

where $R^{(J)}$ is the direct sum of copies of $R$ indexed by the relations.
For $0\leq k<n$, the **$k$th Fitting ideal** $\operatorname{Fit}_k(M)$ is generated
by the determinants of the square submatrices of $A$ with $n-k$ rows and columns.
If there are no such submatrices, the ideal is zero. For $k\geq n$ use the unit ideal,
and at index $-1$ use the zero ideal.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finitely generated module](../../finitely-generated-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Minor Ideal](../../../../LinearAlgebra/multilinear-algebra/coefficient-ideals-and-determinantal-ideals/minor-ideal.md)
- [Presentation independence of the ideals of shifted minors](presentation-independence.md)

## Sources

- The Stacks Project Authors, [Tag 07Z9](https://stacks.math.columbia.edu/tag/07Z9), definition, including index $-1$; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L1413-L1418).
- The Stacks Project Authors, [Tag 07Z8](https://stacks.math.columbia.edu/tag/07Z8), independence of the presentation; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L1356-L1366).
- The Stacks Project Authors, [Tag 07Z9](https://stacks.math.columbia.edu/tag/07Z9), chain of ideals following the definition; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L1420-L1429).
- The Stacks Project Authors, [Tag 07ZA](https://stacks.math.columbia.edu/tag/07ZA), part (1), applied to a generating family; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L1431-L1437).
