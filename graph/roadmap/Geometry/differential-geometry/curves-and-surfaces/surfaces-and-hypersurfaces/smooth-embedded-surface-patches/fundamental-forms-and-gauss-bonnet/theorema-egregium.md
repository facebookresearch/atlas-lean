# Gauss's Theorema Egregium

The Gaussian curvature $K$ of a $C^3$ embedded surface $S \subset \mathbb{R}^3$ is an intrinsic invariant determined solely by the first fundamental form and its first and second derivatives, and is therefore preserved by every local isometry between surfaces.

Let $S_1, S_2 \subset \mathbb{R}^3$ be $C^3$ embedded surfaces equipped with their induced first fundamental forms $I_1, I_2$.

**Intrinsic curvature formula.** In any $C^3$ regular coordinate patch $X : U \to S_1$, the Gaussian curvature $K$ is given purely in terms of $E, F, G$ and their partial derivatives up to second order via the Gauss equations. In particular, in an orthogonal patch ($F \equiv 0$, $E > 0$, $G > 0$),

$$K = -\frac{1}{2\sqrt{EG}}\left(\frac{\partial}{\partial u}\left(\frac{G_u}{\sqrt{EG}}\right) + \frac{\partial}{\partial v}\left(\frac{E_v}{\sqrt{EG}}\right)\right).$$

**Invariance under local isometries.** If $\varphi : V_1 \to V_2$ is a $C^3$ local isometry between open subsets $V_1 \subseteq S_1$ and $V_2 \subseteq S_2$ (so $\varphi^* I_2 = I_1$), then $K_2(\varphi(p)) = K_1(p)$ for every $p \in V_1$.

In particular, no open subset of a round sphere $S^2(R)$ ($K = 1/R^2 > 0$) is locally isometric to any open subset of the Euclidean plane ($K = 0$).

## Depends on

- [Gauss and Codazzi–Mainardi equations](gauss-codazzi-mainardi-equations.md)
- [Recovering surface curvature in a moving coordinate frame](../../curvature-of-hypersurfaces/metric-recovery.md)

## Proof depends on

- [Gauss and Codazzi–Mainardi equations](gauss-codazzi-mainardi-equations.md)
- [Sectional curvature](../../../../differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)

## Sources

- C. F. Gauss, *Disquisitiones generales circa superficies curvas*, Comment. Soc. Reg. Sci. Gotting. Recent. 6 (1827), §12; English translation in P. Dombrowski, *150 Years after Gauss' "Disquisitiones generales circa superficies curvas"*, Astérisque 62 (1979).
- M. P. do Carmo, [*Differential Geometry of Curves and Surfaces*](https://store.doverpublications.com/products/9780486806990), Prentice-Hall, 1976 (rev. 2nd ed., Dover, 2016), §4-3, Theorem 1, p. 232.
- A. Pressley, [*Elementary Differential Geometry*](https://doi.org/10.1007/978-1-84882-891-9), 2nd ed., Springer, 2010, Ch. 10, Theorem 10.2.1, p. 256.
