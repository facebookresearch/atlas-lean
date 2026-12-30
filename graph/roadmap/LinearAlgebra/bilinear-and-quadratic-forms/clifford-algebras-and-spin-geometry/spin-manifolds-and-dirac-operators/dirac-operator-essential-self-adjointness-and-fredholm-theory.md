# Essential self-adjointness, discrete spectrum, and Fredholmness of Dirac operators

On a complete Riemannian manifold without boundary, the Dirac operator of a Dirac bundle is essentially self-adjoint on $L^2$, and on a closed manifold it has discrete real spectrum of finite multiplicities with Fredholm chiral restrictions $D_E^\pm$.

Let $(M, g)$ be a smooth $n$-dimensional Riemannian manifold without boundary ($n \ge 1$) and let $D$ be the Dirac operator of a Dirac bundle $(S, c, \langle\cdot,\cdot\rangle_S, \nabla^S)$.

1. **Essential self-adjointness on complete manifolds (Chernoff):** If $(M, g)$ is geodesically complete, then $D$ with initial domain $\Gamma_c^\infty(M, S) \subset L^2(M, S)$ is **essentially self-adjoint** (its closure is the unique self-adjoint extension of $D$).
2. **Discrete spectrum and Fredholmness on closed manifolds:** If $M$ is compact without boundary, then:
   - $D$ is self-adjoint on the first Sobolev space $H^1(M, S)$ with compact resolvent, so its spectrum is a discrete, unbounded subset of $\mathbb{R}$ consisting solely of eigenvalues with finite-dimensional eigenspaces spanned by smooth eigensections, and $L^2(M, S)$ admits a Hilbert orthonormal basis of eigensections;
   - when $(M, g)$ is a closed oriented even-dimensional spin manifold ($n = 2m$) and $(E, \langle\cdot,\cdot\rangle_E, \nabla^E)$ is a smooth Hermitian vector bundle with metric-compatible connection, the chiral operators $D_E^\pm : H^1(M, \Sigma^\pm M \otimes E) \to L^2(M, \Sigma^\mp M \otimes E)$ are **Fredholm** with smooth finite-dimensional kernels and well-defined analytical index $\operatorname{ind}(D_E^+) = \dim_{\mathbb{C}} \ker D_E^+ - \dim_{\mathbb{C}} \ker D_E^-$.

## Expansion

A proof requires establishing the following analytic and elliptic-PDE prerequisites before decomposing into leaf theorem pages:

1. **Complete-manifold cutoff argument:** Existence of smooth compactly supported Lipschitz cutoff functions $\chi_R$ with $\|\nabla \chi_R\|_\infty \to 0$ on complete Riemannian manifolds, proving $\ker(D^* \pm i) = 0$ via $[D, \chi_R] = (\operatorname{grad}\chi_R)\cdot$.
2. **Elliptic regularity and Gårding estimates on vector bundles:** Sobolev spaces $H^s(M, S)$ on closed manifolds, interior elliptic regularity ($\ker D \subset \Gamma^\infty$), and the elliptic estimate $\|\psi\|_{H^1} \le C(\|D\psi\|_{L^2} + \|\psi\|_{L^2})$.
3. **Compact resolvent and Fredholm theory:** Rellich–Kondrachov compactness of $H^1(M, S) \hookrightarrow L^2(M, S)$ on closed manifolds, the spectral theorem for unbounded self-adjoint operators with compact resolvent, and Atkinson's criterion yielding Fredholmness of $D_E^\pm$.

## Depends on

- [Principal symbol, ellipticity, and formal self-adjointness of the Dirac operator](dirac-operator-ellipticity-and-self-adjointness.md)

## Proof depends on

- [Principal symbol, ellipticity, and formal self-adjointness of the Dirac operator](dirac-operator-ellipticity-and-self-adjointness.md)
- [Rellich–Kondrachov, compactness form](../../../../Analysis/function-spaces/rellich-kondrachov-theorem/is-compact-rellich-ball.md)
- [Smoothness of distributional solutions for the Hodge Laplacian](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/regularity-of-the-hodge-laplacian.md)
- [Finite dimension of the space of harmonic forms](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/finite-dimensional-harmonic-space.md)
- [Solvability of the Hodge equation on smooth forms](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/solvability-of-the-hodge-laplacian.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165) and Ch. III (pp. 166–277).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 4.
- P. R. Chernoff, [*Essential self-adjointness of powers of generators of hyperbolic equations*](https://doi.org/10.1016/0022-1236(73)90003-7), Journal of Functional Analysis 12 (1973), 401–414.
