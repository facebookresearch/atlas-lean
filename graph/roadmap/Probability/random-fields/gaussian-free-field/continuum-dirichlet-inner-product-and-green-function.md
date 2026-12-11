# Planar Dirichlet inner product and Green's function

On a planar Greenian domain $D$, the Dirichlet inner product $(f, g)_\nabla = \frac{1}{2\pi}\int_D \nabla f \cdot \nabla g\,dx$ defines the Hilbert space $H_0^1(D)$, and the Dirichlet Green's function $G_D$ is the kernel of $(-\frac{1}{2\pi}\Delta)^{-1}$ with zero boundary values.

Let $D \subsetneq \mathbb{C}$ be a planar Greenian domain (an open connected set whose complement has positive logarithmic capacity, in particular any bounded domain or proper simply connected domain). Define the **Dirichlet inner product** on smooth compactly supported functions $f, g \in C_c^\infty(D)$ by

$$
(f, g)_\nabla := \frac{1}{2\pi} \int_D \nabla f(x) \cdot \nabla g(x)\, dx,
$$

with the factor $\frac{1}{2\pi}$ of Duplantier and Sheffield (2011); Sheffield (2007) and Berestycki and Powell omit it. Let $H_0^1(D)$ denote the Hilbert-space completion of $C_c^\infty(D)$ under $\|\cdot\|_\nabla$. Let $G_D(x, y)$ be the Dirichlet Green's function for $-\frac{1}{2\pi}\Delta$ on $D$, given by $G_D(x, y) = -\log |x - y| + h_x(y)$, where $h_x$ is harmonic on $D$ with boundary values $h_x(y) = \log|x - y|$ for $y \in \partial D$, so that $G_D(x, \cdot)$ vanishes on $\partial D$ (for the unit disk $\mathbb{D}$, $G_{\mathbb{D}}(x, y) = \log \left|\frac{1 - \bar{x} y}{x - y}\right|$).

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Sheffield, *Gaussian free fields for mathematicians*, Probab. Theory Related Fields 139 (2007), 521–541, [Springer](https://doi.org/10.1007/s00440-006-0050-1), Section 2.1.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering as in arXiv:2404.16642v2, Chapter 1, Section 1.2, Definition 1.11, and Section 1.5, Definitions 1.39 and 1.40.
