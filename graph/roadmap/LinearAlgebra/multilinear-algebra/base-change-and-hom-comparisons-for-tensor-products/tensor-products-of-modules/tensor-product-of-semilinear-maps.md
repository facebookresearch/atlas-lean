# Tensor product of semilinear maps

Let $\sigma:R\to S$ be a homomorphism of commutative semirings, $M,N$ semimodules over $R$, and $M',N'$ semimodules over $S$. Suppose $f:M\to M'$ and $g:N\to N'$ are both $\sigma$-semilinear: they are additive and carry multiplication by $r\in R$ to multiplication by $\sigma(r)$. Their *tensor product* is the unique $\sigma$-semilinear map

$$f\otimes g:M\otimes_R N\longrightarrow M'\otimes_S N',\qquad m\otimes n\longmapsto f(m)\otimes g(n).$$

For a commutative ring $S=R$ and $\sigma=\mathrm{id}_R$, this is the tensor product of two $R$-linear maps.

## Sources

- Mathlib, [`TensorProduct.map` and `TensorProduct.map_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L56-L64) and [`TensorProduct.ext'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L133-L136).
