# Vacuum Einstein constraint equations on a spacelike slice

The induced Riemannian metric $\bar g$ and second fundamental form $k$ of a spacelike hypersurface in a vacuum spacetime must satisfy the nonlinear Hamiltonian and momentum constraint equations.

Let $n \ge 3$ and let $(M, g)$ be a smooth $(n+1)$-dimensional Lorentzian manifold of signature $(-, +, \dots, +)$. Let $\Sigma \subset M$ be a smooth embedded spacelike hypersurface with future-directed unit normal $u$ ($g(u, u) = -1$), induced Riemannian metric $\bar g$, Levi-Civita connection $\bar\nabla$, scalar curvature $R(\bar g)$, and second fundamental form $k(X, Y) = g(\nabla_X u, Y)$ for $X, Y \in T\Sigma$.

From the Gauss and Codazzi equations for a spacelike hypersurface in signature $(-, +, \dots, +)$, the normal-normal and normal-tangential components of the Einstein tensor $G = \operatorname{Ric}(g) - \frac{1}{2} S(g)\,g$ satisfy

$$
2 G(u, u) = R(\bar g) + (\operatorname{tr}_{\bar g} k)^2 - |k|_{\bar g}^2, \qquad G(u, X) = (\operatorname{div}_{\bar g} k - d(\operatorname{tr}_{\bar g} k))(X)
$$

for every $X \in T\Sigma$, where $(\operatorname{div}_{\bar g} k)_j = \bar\nabla^i k_{ij}$ and $|k|_{\bar g}^2 = \bar g^{ia}\bar g^{jb} k_{ij} k_{ab}$.

A **vacuum Einstein initial data set** is a triple $(\Sigma, \bar g, k)$ consisting of a smooth $n$-manifold $\Sigma$, a Riemannian metric $\bar g$, and a symmetric covariant $2$-tensor $k$ on $\Sigma$ satisfying the **Hamiltonian constraint** and **momentum constraint**:

$$
R(\bar g) + (\operatorname{tr}_{\bar g} k)^2 - |k|_{\bar g}^2 = 0, \qquad \operatorname{div}_{\bar g} k - d(\operatorname{tr}_{\bar g} k) = 0.
$$

With a cosmological constant $\Lambda$, matter energy density $\mu = T(u, u)$, and momentum density $J(X) = -T(u, X)$ ($X \in T\Sigma$), the field equation $G + \Lambda g = \kappa T$ gives $2G(u, u) = 2\Lambda + 2\kappa\mu$ and $G(u, X) = -\kappa J(X)$, so the right-hand sides of the Hamiltonian and momentum constraints become $2\Lambda + 2\kappa\mu$ and $-\kappa J$ respectively. For a time-symmetric vacuum slice ($k = 0$), the momentum constraint is trivial and the Hamiltonian constraint reduces to zero scalar curvature $R(\bar g) = 0$.

## Depends on

- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Contracted Bianchi identity and local stress-energy conservation](../../physical-cosmology/general-relativity-foundations/contracted-bianchi-conservation.md)

## Proof depends on

- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)

## Sources

- Y. Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford Mathematical Monographs, Oxford University Press, 2009. https://doi.org/10.1093/acprof:oso/9780199230723.001.0001, Chapter VI, §3 (Gauss–Codazzi equations and Einstein constraint equations).
- H. Ringström, *The Cauchy Problem in General Relativity*, ESI Lectures in Mathematics and Physics, European Mathematical Society, 2009. https://doi.org/10.4171/053, Chapter 14, §14.1 (initial data and the vacuum constraint equations).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, Chapter 10, §10.2, eqs. (10.2.28)–(10.2.30) (Hamiltonian and momentum constraints).
