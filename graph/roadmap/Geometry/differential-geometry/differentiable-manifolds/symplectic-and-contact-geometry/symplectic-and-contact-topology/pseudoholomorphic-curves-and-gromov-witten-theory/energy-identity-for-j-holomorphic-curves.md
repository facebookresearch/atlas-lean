# Energy–area identity for $J$-holomorphic curves

For an $\omega$-compatible almost complex structure, the Dirichlet energy of a smooth map from a Riemann surface equals its symplectic area plus the $L^2$-norm squared of $\bar\partial_J u$, so $J$-holomorphic curves minimize energy in their homology class.

Let $(\Sigma, j)$ be a compact Riemann surface (possibly with boundary) equipped with a $j$-compatible metric, and let $(M, \omega)$ be a symplectic manifold with an $\omega$-compatible almost complex structure $J$ and induced metric $g_J(v, w) = \omega(v, Jw)$.

1. For every smooth map $u : \Sigma \to M$, integrating the pointwise energy decomposition gives the **energy identity**

    $$
    E(u) = \frac{1}{2}\int_\Sigma |du|_J^2\,\mathrm{dvol}_\Sigma = \int_\Sigma u^*\omega + \int_\Sigma |\bar\partial_J u|_J^2\,\mathrm{dvol}_\Sigma.
    $$

2. If $u$ is $J$-holomorphic ($\bar\partial_J u = 0$), then $E(u) = \int_\Sigma u^*\omega \ge 0$, with equality $E(u) = 0$ if and only if $u$ is locally constant.

3. When $\Sigma$ is closed (compact without boundary), the energy of any $J$-holomorphic curve $u : \Sigma \to M$ depends only on its homology class $A = u_*[\Sigma] \in H_2(M; \mathbb Z)$:

    $$
    E(u) = \int_\Sigma u^*\omega = \langle [\omega], A \rangle.
    $$

    For merely $\omega$-tame $J$ on a compact subset $K \subset M$, there exists a constant $C \ge 1$ such that $C^{-1} E(u) \le \int_\Sigma u^*\omega \le C E(u)$ for every $J$-holomorphic curve in $K$.

## Depends on

- [Global tame and compatible almost complex structures on symplectic manifolds](tame-and-compatible-almost-complex-structures-on-manifolds.md)
- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)

## Proof depends on

- [Global tame and compatible almost complex structures on symplectic manifolds](tame-and-compatible-almost-complex-structures-on-manifolds.md)
- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)

## Sources

- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), Lemma 2.2.1 (Energy identity for $J$-holomorphic curves).
- M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347, [doi:10.1007/BF01388806](https://doi.org/10.1007/BF01388806), §1.2 (Area–energy identity).
