# Tensor products of surjective module maps are surjective

Let $R$ be a commutative semiring and let $M,M',N,N'$ be $R$-semimodules. Suppose $u:M\to M'$ and $v:N\to N'$ are surjective $R$-linear maps. Then the linear map $u\otimes v:M\otimes_R N\to M'\otimes_R N'$ sending $m\otimes n$ to $u(m)\otimes v(n)$ is surjective.

## Remarks

Conrad, *Tensor Products II*, Theorem 2.12 (p. 6), states the commutative-ring case.

## Sources

- Keith Conrad, *Tensor Products II*, PDF of 6 July 2025, <https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod2.pdf>, Theorem 2.12, p. 6, with the map on elementary tensors defined at the start of §2, p. 1, and recalled in the proof of Theorem 2.5, p. 3.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`TensorProduct.map_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean#L181 "TensorProduct.map_surjective").
