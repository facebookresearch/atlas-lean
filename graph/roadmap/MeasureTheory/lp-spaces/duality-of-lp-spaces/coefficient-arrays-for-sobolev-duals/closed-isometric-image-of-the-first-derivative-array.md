# Closed isometric image of the first derivative array

Let $\Omega\subseteq\mathbb R^n$ be open and $1<p<\infty$. For a real $u\in W^{1,p}_0(\Omega)$ form the array $Tu=(u,D_1u,\ldots,D_nu)$, where $D_j$ is the weak partial derivative in direction $j$. Give the product of $n+1$ copies of $L^p(\Omega)$ the norm

$$
N_p(a)=\left(\sum_{j=0}^n\|a_j\|_{L^p(\Omega)}^p\right)^{1/p}.
$$

With the Sobolev norm $\bigl(\|u\|_{L^p(\Omega)}^p+\sum_{j=1}^n\|D_j u\|_{L^p(\Omega)}^p\bigr)^{1/p}$, $T$ is a linear isometry onto a closed subspace of this product.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Completeness of Sobolev spaces on open domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): the zero-boundary space is a closed subspace of the complete Sobolev space. A convergent sequence of arrays therefore has Cauchy preimages converging in the zero-boundary space; their limit maps to the array limit.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.4, proof of Theorem 2.28, first paragraph, p. 49](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=52).
