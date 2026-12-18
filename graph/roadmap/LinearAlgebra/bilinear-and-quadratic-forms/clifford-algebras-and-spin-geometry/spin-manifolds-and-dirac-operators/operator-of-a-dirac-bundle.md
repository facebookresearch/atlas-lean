# The operator of a Dirac bundle

Let $(M,g)$ be a smooth Riemannian manifold of dimension $n\ge1$. No orientation or spin structure is required. Let $S$ be a real Riemannian or complex Hermitian Dirac bundle on $M$, with Clifford action $c$ and compatible metric connection $\nabla^S$. Use $g$ to identify cotangent vectors with tangent vectors: for a covector $\xi$ write $c(\xi)=c(\xi^\sharp)$.

The **Dirac operator** on smooth sections of $S$ is $D=c\circ\nabla^S$. In a local orthonormal frame $e_1,\ldots,e_n$ with dual coframe $e^1,\ldots,e^n$, it acts by

$$
D\psi=\sum_{j=1}^n c(e^j)\nabla^S_{e_j}\psi.
$$

The $L^2$ pairing uses the fiber metric and the Riemannian volume density.

## Depends on

- [Clifford bundle and Clifford module (Dirac) bundle of a Riemannian manifold](clifford-bundle-and-clifford-module-bundle.md)

## Proof depends on

None; this is a definition.

## Sources

- S. Cecchini and R. Zeidler, [*Scalar and mean curvature comparison via the Dirac operator*](https://msp.org/gt/2024/28-3/gt-v28-n3-p06-s.pdf), *Geometry & Topology* **28** (2024), §2, pp. 1176–1177, Definition 2.1 and the following formula (Hermitian bundles).
- C. Bär, [*Spectral bounds for Dirac operators on open manifolds*](https://arxiv.org/pdf/0810.5598v1), arXiv:0810.5598v1, §2, pp. 2–3 (real and complex bundles, on each connected component).
- C. Bär and W. Ballmann, [*Boundary value problems for elliptic differential operators of first order*](https://arxiv.org/pdf/1101.1196v2), arXiv:1101.1196v2, Definition 2.1 and Remark 2.2, pp. 14–15, and §2.2, p. 17 (the volume density and the integral pairing).
