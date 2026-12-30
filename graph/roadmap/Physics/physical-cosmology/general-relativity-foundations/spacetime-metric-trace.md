# Metric trace on spacetime

Let $p$ be a point of a smooth four-dimensional spacetime $(M,g)$ of signature $(-,+,+,+)$. To take the **metric trace** of a bilinear form $B$ on $T_pM$, raise its first index and take the trace of the resulting endomorphism. The endomorphism $B^\sharp:T_pM\to T_pM$ is specified by

$$
g_p(u,B^\sharp v)=B(u,v)\qquad(u,v\in T_pM).
$$

In any basis $(e_0,e_1,e_2,e_3)$ of $T_pM$, write $g^{ab}$ for the entries of the inverse of the matrix $(g_p(e_a,e_b))$ and $B_{ab}=B(e_a,e_b)$. The contraction is

$$
\operatorname{tr}_{g_p} B := \sum_{a,b=0}^{3} g^{ab}B_{ab}.
$$

## Depends on

- [Spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md)
- [Lorentzian metric](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Trace of a square matrix](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)

## Proof depends on

- [A Lorentzian metric is nondegenerate](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/nondegenerate.md): for the inverse metric.

## Sources

- É. Gourgoulhon and J. L. Jaramillo, *A 3+1 perspective on null hypersurfaces and isolated horizons*, Physics Reports 423 (2006), 159–294. Numbering follows [arXiv:gr-qc/0503113v2](https://arxiv.org/abs/gr-qc/0503113v2), §1.2, pp. 9–12, Eqs. (1.10)–(1.12) and the text following (1.12) (raising the first index of a bilinear form); §5.6, Eq. (5.65) (the trace convention applied to the second fundamental form).
