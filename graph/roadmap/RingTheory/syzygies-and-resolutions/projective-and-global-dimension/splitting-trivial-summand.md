# Splitting off a trivial summand

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). Let

$$
\cdots \xrightarrow{\varphi_{i+1}} R^{n_i} \xrightarrow{\varphi_i} R^{n_{i-1}} \xrightarrow{\varphi_{i-1}} \cdots
$$

be a complex of finite [free $R$-modules](../../../LinearAlgebra/bases-and-dimension/free-module.md), where each $n_j$ is a nonnegative integer (with $R^0 = 0$)
and each $\varphi_j$ is an [$R$-linear map](../../../Algebra/modules/linear-map.md). If, for some $i$, some matrix coefficient of the map
$\varphi_i$ is invertible in $R$, then the displayed complex is isomorphic, as a complex, to the
direct sum of the complex

$$
\cdots \to R^{n_{i+2}} \xrightarrow{\varphi_{i+2}} R^{n_{i+1}} \to R^{n_i - 1} \to R^{n_{i-1} - 1} \to R^{n_{i-2}} \xrightarrow{\varphi_{i-2}} R^{n_{i-3}} \to \cdots
$$

and the complex $\cdots \to 0 \to R \to R \to 0 \to \cdots$ in which the map $R \to R$ is the
identity map.

## Depends on

- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)

## Proof depends on

None.

## Expansion

Prove Stacks Lemma 10.102.2.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.102, Lemma 10.102.2.
