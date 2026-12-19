# Trading generators for dimension in matrix mortality

For positive integers $k$ and $d$, the two-generator construction takes as input $k$ integer matrices of size $d\times d$. Its target is a pair of integer matrices of size $kd\times kd$. In each problem the question is whether some nonempty product, with repetitions allowed, equals the zero matrix.

## Expansion

Specify the two matrices in terms of the input generators. Identify the products of the pair that encode products of the input, and account for the converse: why does a zero product of the pair certify mortality of the input?

## Depends on

- [The matrix mortality problem](the-matrix-mortality-problem.md)

## Proof depends on

None.

## Sources

- J. Cassaigne and J. Karhumäki, [“Examples of undecidable problems for 2-generator matrix semigroups”](https://doi.org/10.1016/S0304-3975(98)00029-2), *Theoretical Computer Science* 204 (1998), pp. 29–34, the reduction cited as reference 3 in Neary's [Corollary 12](https://doi.org/10.4230/LIPIcs.STACS.2015.649).
- V. Halava, T. Harju and M. Hirvensalo, [“Undecidability Bounds for Integer Matrices Using Claus Instances”](https://doi.org/10.1142/S0129054107005066), *International Journal of Foundations of Computer Science* 18 (2007), pp. 931–948: §4 of the [authors' copy](https://users.utu.fi/harju/articles/HHH_ClausInst.pdf), paragraph immediately before Theorem 11 (the dimension change) and Theorem 11 (its application with seven generators).
