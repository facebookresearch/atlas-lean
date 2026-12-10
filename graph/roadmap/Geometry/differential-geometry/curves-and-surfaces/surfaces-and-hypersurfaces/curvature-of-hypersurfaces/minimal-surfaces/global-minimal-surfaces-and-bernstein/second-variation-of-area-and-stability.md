# Second variation of area and stability of minimal surfaces

For a compactly supported normal variation $u N$ of an oriented minimal surface $S \subset \mathbb{R}^3$, the second derivative of area is given by the quadratic form $\int_S (|\nabla u|^2 + 2K u^2)\,dA$, defining the stability operator $L = \Delta - 2K$.

Let $S \subset \mathbb{R}^3$ be an oriented smooth minimal immersion ($H \equiv 0$, so $|A|^2 = \kappa_1^2 + \kappa_2^2 = -2\kappa_1\kappa_2 = -2K \ge 0$) with unit normal $N$. Let $u \in C_c^\infty(S \setminus \partial S)$ be a compactly supported smooth function, and consider the normal variation $X_t(p) = p + t u(p) N(p)$ for $|t| < \varepsilon$ sufficiently small that $X_t$ remains an immersion.

Let $\Omega \subset S$ be any compact smooth subsurface containing $\operatorname{supp}(u)$. Then the first variation of area on $\Omega$ vanishes, and the second variation satisfies

$$\left.\frac{d^2}{dt^2}\right|_{t=0} \mathrm{Area}(X_t(\Omega)) = \int_S \left(|\nabla u|^2 - |A|^2 u^2\right) dA = \int_S \left(|\nabla u|^2 + 2K u^2\right) dA = -\int_S u (\Delta u - 2K u)\,dA,$$

where $\Delta = \operatorname{div} \circ \nabla$ is the Laplace–Beltrami operator of the induced metric. The minimal surface $S$ is **stable** if this quadratic form is nonnegative for every $u \in C_c^\infty(S \setminus \partial S)$.

## Depends on

- [Area variation with the boundary held fixed](../area-variation.md)
- [Second fundamental form, shape operator, and curvatures of a surface](../../../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Area variation with the boundary held fixed](../area-variation.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Riemannian gradient](../../../../../differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)

## Sources

- T. H. Colding and W. P. Minicozzi II, [*A Course in Minimal Surfaces*](https://doi.org/10.1090/gsm/121), AMS GSM 121, 2011, Ch. 1, §8, Theorem 1.32, pp. 42–45.
- R. Osserman, *A Survey of Minimal Surfaces*, 2nd ed., Dover, 1986, §1.
