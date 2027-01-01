# Covariant derivative of a covariant tensor field

A connection differentiates a covariant tensor field with one correction for each argument.

Let $M$ be a smooth real manifold of finite dimension $n$ with a smooth connection $\nabla$ on $TM$. In local coordinates write $\partial_i$ for the coordinate fields and $\nabla_{\partial_i}\partial_j=\sum_{k=1}^n\Gamma^k_{ij}\partial_k$. For an integer $r\ge 0$ and a smooth covariant $r$-tensor field $A$, its covariant derivative is the covariant $(r+1)$-tensor field with components

$$
(\nabla A)_{i j_1\ldots j_r}=\nabla_i A_{j_1\ldots j_r}
=\partial_i A_{j_1\ldots j_r}-\sum_{s=1}^r\sum_{k=1}^n\Gamma^k_{i j_s} A_{j_1\ldots j_{s-1} k j_{s+1}\ldots j_r}.
$$

For a function ($r=0$), the sum is empty and the derivative is the ordinary differential.

## Depends on

- [Covariant derivative on a vector bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md)

## Proof depends on

- [The connection on covariant tensors determined by evaluation](connection-on-covariant-tensors-by-evaluation.md), for the dual connection and the change of all lower indices, including the direction of differentiation.

## Sources

- Sean M. Carroll, [*Lecture Notes on General Relativity*](https://arxiv.org/pdf/gr-qc/9712019v1#page=63), arXiv:gr-qc/9712019v1, §3, pp. 56–58, (3.1), property 4 on p. 57 and (3.12)–(3.13).
