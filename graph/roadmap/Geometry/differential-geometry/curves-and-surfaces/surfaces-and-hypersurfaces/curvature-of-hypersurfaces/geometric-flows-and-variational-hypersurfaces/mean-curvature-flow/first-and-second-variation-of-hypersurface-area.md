# First and second variation of hypersurface area and the Jacobi operator

For a normal variation $\phi\nu$ of a two-sided hypersurface $\Sigma^n \subset (N^{n+1}, \bar g)$, the first variation of area is $\int_\Sigma H\phi\,d\mu$ (making mean curvature flow the $L^2$-gradient flow of area), and at a minimal or volume-preserving CMC hypersurface the second variation is governed by the Jacobi operator $L_\Sigma = \Delta_\Sigma + |A|^2 + \overline{\operatorname{Ric}}(\nu, \nu)$.

Let $(N^{n+1}, \bar g)$ ($n \ge 1$) be a smooth Riemannian manifold without boundary and let $F_0 : \Sigma^n \to N^{n+1}$ be a smooth two-sided immersed hypersurface with unit normal $\nu$, second fundamental form $h(X, Y) = \bar g(\bar\nabla_X \nu, Y)$, squared norm $|A|^2 = |h|_g^2$, scalar mean curvature $H = \operatorname{tr}_g(h)$, and induced volume measure $d\mu$. Let $F : \Sigma^n \times (-\varepsilon, \varepsilon) \to N^{n+1}$ be a smooth variation with $F(\cdot, 0) = F_0$, compact support in $\Sigma^n \setminus \partial\Sigma^n$, and initial normal velocity $\partial_s F|_{s=0} = \phi\nu$ ($\phi \in C_c^\infty(\Sigma^n \setminus \partial\Sigma^n)$).

1. (**First variation of area.**) On any compact domain $\Omega \subseteq \Sigma^n$ containing $\operatorname{supp}(\phi)$,

$$\left.\frac{d}{ds}\right|_{s=0} \operatorname{Area}(F_s(\Omega)) = \int_\Sigma H \phi\,d\mu = -\int_\Sigma \bar g(\mathbf{H}, \phi\nu)\,d\mu.$$

Thus minimal hypersurfaces ($H \equiv 0$) are critical points of area, constant-mean-curvature (CMC) hypersurfaces ($H \equiv c$) are critical points of area under volume-preserving variations ($\int_\Sigma \phi\,d\mu = 0$), and mean curvature flow ($\phi = -H$) decreases area at rate $\frac{d}{dt}\operatorname{Area}(M_t) = -\int_{M_t} H^2\,d\mu \le 0$.

2. (**Second variation, Jacobi operator, stability, and Morse index.**) If $\Sigma^n$ is minimal ($H \equiv 0$), or if $\Sigma^n$ is CMC and the variation preserves enclosed volume to second order (in particular $\int_\Sigma \phi\,d\mu = 0$), then

$$\left.\frac{d^2}{ds^2}\right|_{s=0} \operatorname{Area}(F_s(\Omega)) = \int_\Sigma \left(|\nabla_\Sigma \phi|^2 - \bigl(|A|^2 + \overline{\operatorname{Ric}}(\nu, \nu)\bigr)\phi^2\right) d\mu = -\int_\Sigma \phi\,L_\Sigma \phi\,d\mu,$$

where $L_\Sigma \phi = \Delta_\Sigma \phi + \bigl(|A|^2 + \overline{\operatorname{Ric}}(\nu, \nu)\bigr)\phi$ is the self-adjoint elliptic **Jacobi (stability) operator**. A minimal hypersurface $\Sigma^n$ is **stable** if $-\int_\Sigma \phi L_\Sigma \phi\,d\mu \ge 0$ for all $\phi \in C_c^\infty(\Sigma^n \setminus \partial\Sigma^n)$; when $\Sigma^n$ is closed, its **Morse index** $\operatorname{ind}(\Sigma)$ is the finite number of negative eigenvalues of $-L_\Sigma$ counted with multiplicity, and its **nullity** is $\dim\ker L_\Sigma$.

## Depends on

- [Area variation with the boundary held fixed](../../minimal-surfaces/area-variation.md)
- [Second fundamental form of a level set](../../curvature-of-regular-level-sets/level-set-second-fundamental-form.md)
- [Mean curvature of a level set](../../curvature-of-regular-level-sets/level-set-mean-curvature.md)
- [Ricci curvature](../../../../../differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/ricci.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Riemannian volume](../../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Area variation with the boundary held fixed](../../minimal-surfaces/area-variation.md)
- [Riemann curvature endomorphism](../../../../../differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Riemannian gradient](../../../../../differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Riemannian volume](../../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Sources

- J. Simons, [*Minimal varieties in Riemannian manifolds*](https://doi.org/10.2307/1970556), Ann. of Math. (2) 88 (1968), 62–105, §3, Theorem 3.2.2.
- T. H. Colding and W. P. Minicozzi II, [*A Course in Minimal Surfaces*](https://doi.org/10.1090/gsm/121), AMS Graduate Studies in Mathematics 121, 2011, Ch. 1, §§1.7–1.8, pp. 39–45.
- C. Mantegazza, [*Lecture Notes on Mean Curvature Flow*](https://doi.org/10.1007/978-3-0348-0145-4), Birkhäuser, 2011, Ch. 1, §1.3.
