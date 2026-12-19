# Scalar extension of Hasse–Schmidt derivations

**Proposition (Tirado Hernández, Proposition 3.3, §3.2, p. 10).** Let $k\to L$ be a homomorphism of commutative rings, let $A$ be a commutative $k$-algebra, and put $A_L=A\otimes_k L$. Let $m\ge 1$ be finite. If $D=(D_0,\ldots,D_m)$ is a Hasse–Schmidt derivation over $k$ on $A$, then there is a unique Hasse–Schmidt derivation $\widetilde D$ over $L$ on $A_L$ whose restriction along $a\mapsto a\otimes 1$ agrees componentwise with $D$ followed by that same map. Its components satisfy

$$
\widetilde D_i(a\otimes u)=D_i(a)\otimes u \qquad (a\in A,\ u\in L,\ 0\le i\le m).
$$

Here a Hasse–Schmidt derivation of length $m$ is a sequence of base-linear maps with $D_0=\mathrm{id}$ and $D_r(ab)=\sum_{i+j=r}D_i(a)D_j(b)$ for $0\le r\le m$.

## Depends on

- [Linear maps out of an extension of scalars](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/extension-of-scalars.md) gives the componentwise extension of the linear maps.

## Sources

- María de la Paz Tirado Hernández, [*On the behavior of modules of $m$-integrable derivations in the sense of Hasse-Schmidt under base change*](https://doi.org/10.1016/j.aim.2020.107235), *Advances in Mathematics* **370** (2020), article 107235. [arXiv:1905.01704v1](https://arxiv.org/abs/1905.01704v1): Definition 1.1, p. 2; Proposition 3.3, §3.2, p. 10.
