# Splitting off a trivial summand

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). Let

$$
\cdots \xrightarrow{\varphi_{i+1}} R^{n_i} \xrightarrow{\varphi_i} R^{n_{i-1}} \xrightarrow{\varphi_{i-1}} \cdots
$$

be a complex of finite [free $R$-modules](../../../LinearAlgebra/bases-and-dimension/free-module.md) and [$R$-linear maps](../../../Algebra/modules/linear-map.md) $\varphi_j$, with nonnegative integers $n_j$ and $R^0 = 0$. Fix an index $i$ and suppose that one entry of the matrix of $\varphi_i$ is a [unit](../../../GroupTheory/semigroups-and-monoids/ring-unit.md) of $R$. Then a copy of the identity map $R \to R$, sitting in degrees $i$ and $i-1$, splits off: up to isomorphism of complexes, the given complex is the direct sum of the complex that is $R \xrightarrow{\mathrm{id}} R$ in those two degrees and zero elsewhere, and a complex of finite free modules of the shape

$$
\cdots \to R^{n_{i+2}} \xrightarrow{\varphi_{i+2}} R^{n_{i+1}} \to R^{n_i - 1} \to R^{n_{i-1} - 1} \to R^{n_{i-2}} \xrightarrow{\varphi_{i-2}} R^{n_{i-3}} \to \cdots,
$$

whose ranks drop by one in degrees $i$ and $i-1$ and whose maps out of all degrees other than $i+1$, $i$ and $i-1$ are the original ones.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

None.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.102, Lemma 10.102.2.
