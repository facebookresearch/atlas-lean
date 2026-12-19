# Coefficient of a power of a formal series

Let $R$ be a commutative semiring and let $G(z)=\sum_{j\ge 0}g_jz^j$ be a formal power series over $R$. For nonnegative integers $k$ and $n$, let $J_{k,n}$ consist of all ordered $k$-tuples of nonnegative integers with sum $n$. Then

$$
[z^n]G(z)^k = \sum_{(j_1,\ldots,j_k)\in J_{k,n}} \prod_{i=1}^k g_{j_i}.
$$

For $k=0$ the empty tuple has sum zero and its product is one.

## Sources

- Pinned Mathlib: [coefficient of a power of a formal power series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L651-L657 "PowerSeries.coeff_pow").
