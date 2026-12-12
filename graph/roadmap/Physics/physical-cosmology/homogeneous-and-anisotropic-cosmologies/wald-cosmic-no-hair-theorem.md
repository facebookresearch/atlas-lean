# Wald's cosmic no-hair theorem for Bianchi cosmologies

Every initially expanding spatially homogeneous cosmology of Bianchi type I–VIII with a positive cosmological constant and matter obeying the dominant and strong energy conditions approaches the de Sitter solution exponentially fast, on the Hubble time scale $\sqrt{3/\Lambda}$.

Setting: units $c = 8\pi G = 1$; $(M,g)$ solves $G_{ab} + \Lambda g_{ab} = T_{ab}$ with $\Lambda > 0$. It is spatially homogeneous: a three-dimensional Lie group of Bianchi type I–VIII acts simply transitively by isometries on spacelike hypersurfaces $\Sigma_t$, where $t$ is proper time along the geodesic unit normal $n$. $T_{ab}$ satisfies the dominant energy condition and the strong energy condition $(T_{ab} - \tfrac12 T g_{ab})v^a v^b \ge 0$ for timelike $v$. Let $k_{ab} = \nabla_a n_b$, $K = k^a{}_a$, $\sigma_{ab}$ the trace-free part of $k_{ab}$, $\rho = T_{ab}n^a n^b$, $\mathcal{R}$ the scalar curvature of $\Sigma_t$, and $H_\Lambda = \sqrt{\Lambda/3}$.

**Theorem (Wald 1983).** Suppose $K(t_0) > 0$ and let $[t_0, t_+)$ be the maximal future interval of existence. Then $K(t) \ge 3H_\Lambda$ on $[t_0, t_+)$. If $K(t_0) > 3H_\Lambda$, define $c_0 > 0$ by $K(t_0) = 3H_\Lambda\coth(H_\Lambda c_0)$; then for all $t \in [t_0, t_+)$

$$
3H_\Lambda \le K(t) \le 3H_\Lambda\coth\big(H_\Lambda(t - t_0 + c_0)\big),
$$

$$
\tfrac12\sigma_{ab}\sigma^{ab} + \rho - \tfrac12\mathcal{R} = \tfrac13 K^2 - \Lambda \le \frac{\Lambda}{\sinh^2\big(H_\Lambda(t - t_0 + c_0)\big)},
$$

and each of $\sigma_{ab}\sigma^{ab}$, $\rho$ and $-\mathcal{R}$ is non-negative. If $K(t_0) = 3H_\Lambda$, then $K \equiv 3H_\Lambda$ and $\sigma_{ab}$, $\rho$, $\mathcal{R}$ vanish. In particular, if $t_+ = \infty$, then $K \to 3H_\Lambda$ and $\sigma_{ab}\sigma^{ab}$, $\rho$, $\mathcal{R}$ are $O(e^{-2H_\Lambda t})$. Bianchi IX models are excluded from this statement, since their spatial curvature can be positive; the source shows that they behave in the same way provided $\Lambda$ is sufficiently large compared with the spatial-curvature terms.

## Depends on

- [Einstein's equation with matter](../general-relativity-foundations/einstein-equation-with-matter.md)
- [Spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md)

## Proof depends on

- [Einstein constraint equations](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Contracted Bianchi identity and conservation](../general-relativity-foundations/contracted-bianchi-conservation.md)

## Expansion

1. Define spatially homogeneous spacetimes, the Bianchi classification of three-dimensional real Lie algebras and left-invariant metrics; show the homogeneous slices have geodesic unit normals.
2. Prove that every left-invariant Riemannian metric on a simply connected Lie group of Bianchi type I–VIII has scalar curvature $\mathcal{R} \le 0$.
3. From the Hamiltonian constraint derive $\tfrac13K^2 = \Lambda + \rho + \tfrac12\sigma_{ab}\sigma^{ab} - \tfrac12\mathcal{R}$ and deduce $K^2 \ge 3\Lambda$ using step 2 and $\rho \ge 0$.
4. Derive the Raychaudhuri equation along $n$ and use the strong energy condition to obtain $\dot K \le \Lambda - \tfrac13 K^2$:

    $$
    \dot K = \Lambda - \tfrac13 K^2 - \sigma_{ab}\sigma^{ab} - \big(T_{ab} - \tfrac12 T g_{ab}\big)n^a n^b.
    $$

5. Prove the comparison lemma for this Riccati inequality, giving the $\coth$ bound.
6. Combine steps 3 and 5 to bound $\sigma_{ab}\sigma^{ab}$, $\rho$ and $-\mathcal{R}$; use the dominant energy condition to bound all orthonormal-frame components of $T_{ab}$ by $\rho$.

## Sources

- R. M. Wald, "Asymptotic behavior of homogeneous cosmological models in the presence of a positive cosmological constant", Physical Review D 28 (1983), 2118–2120. DOI: 10.1103/PhysRevD.28.2118. Main result.
- J. Wainwright and G. F. R. Ellis (eds.), Dynamical Systems in Cosmology, Cambridge University Press, 1997. ISBN 978-0-521-55457-2. Bianchi classification and evolution equations.
