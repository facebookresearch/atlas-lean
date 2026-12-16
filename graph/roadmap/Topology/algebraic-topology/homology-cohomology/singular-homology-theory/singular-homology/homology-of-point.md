# Singular homology of a one-point space: $H_0 \cong \mathbb{Z}$ and $H_n = 0$ for $n \neq 0$

Let $X$ be a topological space with exactly one point. Then its singular homology groups are $H_0(X) \cong \mathbb{Z}$ and $H_n(X) = 0$ for every integer $n \neq 0$.

## Proof sketch

For each $n \ge 0$ there is exactly one singular $n$-simplex $\sigma_n$, so $C_n(X) \cong \mathbb{Z}$; for $n < 0$, $C_n(X) = 0$. By the definition of the singular boundary map, $\partial \sigma_n = \sum_{i=0}^n (-1)^i \sigma_{n-1}$. This is $0$ for $n$ odd and $\sigma_{n-1}$ for $n \ge 2$ even. The chain complex is therefore $\cdots \to \mathbb{Z} \xrightarrow{\cong} \mathbb{Z} \xrightarrow{0} \mathbb{Z} \xrightarrow{\cong} \mathbb{Z} \xrightarrow{0} \mathbb{Z} \to 0$, whose homology is $\mathbb{Z}$ in degree $0$ and $0$ elsewhere.

## Depends on

- [Integral singular homology](../../hurewicz-theorem/integral-homology.md)
- [Topological space](../../../../topological-spaces/topological-space.md)

## Proof depends on

- [Singular chain complex functor](../singular-chain-complex-functor.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
