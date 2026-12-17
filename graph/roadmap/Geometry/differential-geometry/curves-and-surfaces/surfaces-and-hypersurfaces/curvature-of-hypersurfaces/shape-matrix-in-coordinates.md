# The shape matrix in a regular coordinate basis

Let $X:\Omega\to\Sigma$ be a smooth regular parametrization of a patch of a smooth embedded surface $\Sigma\subset\mathbb R^3$, with $\Omega\subset\mathbb R^2$ open. Write $x^1=u$, $x^2=v$, $X_i=\partial X/\partial x^i$, and $X_{ij}=\partial^2X/\partial x^i\partial x^j$ for $i,j\in\{1,2\}$. Choose a smooth unit normal field $N$ on the patch. In the ordered tangent basis $(X_1,X_2)$, the first and second fundamental form matrices are $g_{ij}=\langle X_i,X_j\rangle$ and $b_{ij}=\langle X_{ij},N\rangle$, with Euclidean inner products and $N$ evaluated at $X(u,v)$. If $C$ denotes the matrix of the shape operator $S=-dN$ acting on column coordinates in that basis, then

$$
C=g^{-1}b.
$$

Consequently, the Gaussian curvature $K$ and the averaged mean curvature $H$ (the arithmetic mean of the two eigenvalues of $S$, counted with multiplicity) are

$$
K=\frac{\det b}{\det g},\qquad H=\frac12\operatorname{tr}(g^{-1}b).
$$

No orthogonality of $X_1$ and $X_2$ is required.

## Depends on

- [Smooth regular surface chart](../smooth-embedded-surface-patches/is-surface-chart.md)
- [Tangent plane of a smooth embedded surface](../smooth-embedded-surface-patches/tangent-plane-eq-span.md)
- [Orienting a smooth surface in three-space](../orientation-of-an-embedded-surface.md)
- [Second fundamental form, shape operator, and curvatures of a surface](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md)
- [How a changing tangent space determines the shape operator](normal-derivative.md)
- [Reading principal curvatures from second-order contact](quadratic-contact.md)

## Proof depends on

None.

## Sources

- A. Petrunin and S. Zamora Barrera, What is differential geometry?: curves and surfaces, arXiv:2012.11814v7 (2025), Theorem 10.4, pp. 94–95; discussion after Corollary 10.6, pp. 95–96; §10C, p. 93, note 1.
