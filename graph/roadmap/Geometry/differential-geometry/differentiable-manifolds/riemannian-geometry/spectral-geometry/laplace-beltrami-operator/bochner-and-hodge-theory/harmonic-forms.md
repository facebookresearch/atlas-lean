# Harmonic differential forms

Let $(M,g)$ be a compact oriented smooth Riemannian manifold of dimension $n$ without boundary.
For $0\le j\le n$, let $\Omega^j(M)$ be the real vector space of smooth $j$-forms on $M$.
For $0\le j<n$, write $d_j:\Omega^j(M)\to\Omega^{j+1}(M)$ for exterior differentiation and
$\delta_{j+1}:\Omega^{j+1}(M)\to\Omega^j(M)$ for its formal $L^2$ adjoint, the codifferential.
Both maps are real linear.

Fix $0\le k\le n$. The Hodge Laplacian in degree $k$ is the real linear endomorphism of
$\Omega^k(M)$ given by

$$
\Delta_{H,k}=d_{k-1}\circ\delta_k+\delta_{k+1}\circ d_k.
$$

Use the zero spaces $\Omega^{-1}(M)$ and $\Omega^{n+1}(M)$ and the zero maps
$\delta_0,d_{-1},d_n,\delta_{n+1}$. The first summand is zero at $k=0$ and the second
at $k=n$. When $n=0$, both are zero.

In the terminology attributed to Warner and Jost (not read; unverified), a form $\omega\in\Omega^k(M)$
is harmonic when $\Delta_{H,k}\omega=0$. The space of harmonic forms is the real subspace

$$
\mathcal H^k(M)=\ker\bigl(\Delta_{H,k}:\Omega^k(M)\longrightarrow\Omega^k(M)\bigr).
$$

## Depends on

- [Smooth Forms](../../../../differential-forms-and-integration/manifold-differential-forms/smooth-forms.md)
- [Global Forms](../../../../differential-forms-and-integration/manifold-differential-forms/global-forms.md)
- [Exterior derivative on smooth global forms](../../../../differential-forms-and-integration/manifold-differential-forms/d.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)
- [Kernel of a linear map as a submodule of its source](../../../../../../../Algebra/modules/kernel-linear-map.md)

## Proof depends on

None. This is a definition.

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §§6.4–6.5, Theorem 6.11 and Theorem 6.31, pp. 224–253 (not read; unverified).
- J. Jost, [*Riemannian Geometry and Geometric Analysis*](https://doi.org/10.1007/978-3-319-61860-9), 7th ed., Springer, 2017, Ch. 3, §3.3, Theorem 3.3.1 (not read; unverified).
- For the kernel as a subspace: the mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Algebra/Module/Submodule/Ker.lean`, `LinearMap.ker` and `LinearMap.mem_ker`.
