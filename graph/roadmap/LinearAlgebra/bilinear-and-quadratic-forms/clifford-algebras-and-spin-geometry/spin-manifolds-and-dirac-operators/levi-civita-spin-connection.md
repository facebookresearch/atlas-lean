# Levi-Civita spin connection on the spinor bundle

Lifting the Levi-Civita connection $1$-form through the Lie algebra isomorphism $\mathfrak{spin}(n) \xrightarrow{\sim} \mathfrak{so}(n)$ yields the unique principal $\mathrm{Spin}(n)$-connection covering it; its induced covariant derivative on $\Sigma M$ is metric- and Clifford-compatible, giving $\Sigma M$ the structure of a Dirac bundle.

Let $(M, g)$ be an oriented $n$-dimensional Riemannian spin manifold ($n \ge 1$) with spin structure $\Lambda : P_{\mathrm{Spin}(n)}(M) \to P_{\mathrm{SO}(n)}(M)$, Levi-Civita connection $\nabla$ on $TM$, and complex spinor bundle $\Sigma M$.

1. **Principal lift:** Because $\Lambda$ is a covering map and $d\xi_1 : \mathfrak{spin}(n) \xrightarrow{\sim} \mathfrak{so}(n)$ is a Lie algebra isomorphism (trivial for $n = 1$), the $\mathfrak{so}(n)$-valued Levi-Civita connection $1$-form $\omega^{\mathrm{LC}}$ on $P_{\mathrm{SO}(n)}(M)$ lifts uniquely to a principal $\mathrm{Spin}(n)$-connection $1$-form $\tilde{\omega} = (d\xi_1)^{-1}(\Lambda^* \omega^{\mathrm{LC}})$ on $P_{\mathrm{Spin}(n)}(M)$.
2. **Local covariant derivative formula:** Let $\{e_1, \dots, e_n\}$ be a positively oriented local orthonormal tangent frame on $U \subseteq M$ lifted to a local spin frame $\{s_\alpha\}$ of $\Sigma M$, and set $\omega_{ij}(X) = g(\nabla_X e_i, e_j) = -\omega_{ji}(X)$. Under the Riemannian Clifford relation $e_i \cdot e_j + e_j \cdot e_i = -2\delta_{ij}$, the induced covariant derivative $\nabla^\Sigma$ on $\Sigma M$ acts on a local spinor section $\psi$ by

$$
\nabla^\Sigma_X \psi = X(\psi) + \frac{1}{4}\sum_{i, j = 1}^n \omega_{ij}(X)\, e_i \cdot e_j \cdot \psi.
$$

3. **Dirac bundle compatibility:** The connection $\nabla^\Sigma$ is compatible with the Hermitian metric ($X\langle\psi, \phi\rangle = \langle\nabla^\Sigma_X\psi, \phi\rangle + \langle\psi, \nabla^\Sigma_X\phi\rangle$), satisfies the Clifford Leibniz rule $\nabla^\Sigma_X(Y \cdot \psi) = (\nabla_X Y)\cdot\psi + Y\cdot(\nabla^\Sigma_X\psi)$, and in even dimensions $n = 2m$ preserves the chiral splitting ($\nabla^\Sigma \omega_{\mathbb{C}} = 0$, so $\nabla^\Sigma$ restricts to $\Sigma^\pm M$).

## Depends on

- [Complex spinor bundle and chiral half-spinor splitting](spinor-bundle-and-chirality-splitting.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)

## Proof depends on

- [Complex spinor bundle and chiral half-spinor splitting](spinor-bundle-and-chirality-splitting.md)
- [Identification of the Lie algebra of Spin(p, q) with Clifford bivectors](../pin-spin-and-spin-c-groups/spin-lie-algebra-bivector-identification.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 3.
- N. Berline, E. Getzler, and M. Vergne, [*Heat Kernels and Dirac Operators*](https://doi.org/10.1007/978-3-642-58088-8), Springer, 1992, Ch. 3, §3.3 (pp. 110–117).
