# Monotonicity lemma for $J$-holomorphic curves

A $J$-holomorphic curve passing through a point with boundary outside a small metric ball of radius $r$ around that point has symplectic area at least $c\,r^2$ inside the ball, with sharp constant $c = \pi$ in flat Euclidean space.

Let $(M, \omega)$ be a symplectic manifold with smooth $\omega$-compatible almost complex structure $J$ and metric $g_J$, and let $K \subset M$ be a compact subset.

1. **General monotonicity:** There exist constants $r_0 = r_0(K, \omega, J) > 0$ and $c = c(K, \omega, J) > 0$ such that for every point $p \in K$, every $0 < r \le r_0$, and every compact Riemann surface $(\Sigma, j)$ with boundary and smooth $J$-holomorphic map $u : \Sigma \to M$ satisfying $p \in u(\Sigma)$ and $u(\partial\Sigma) \cap B_r(p) = \emptyset$, the area inside the geodesic ball $B_r(p)$ satisfies

    $$
    \operatorname{Area}_{g_J}\bigl(u(\Sigma) \cap B_r(p)\bigr) = \int_{u^{-1}(B_r(p))} u^*\omega \ge c\, r^2.
    $$

2. **Sharp Euclidean constant:** In flat $(\mathbb R^{2n}, \omega_0, J_0)$, the radius threshold is $r_0 = \infty$ and the sharp constant is $c = \pi$: the function $r \mapsto r^{-2}\operatorname{Area}(u(\Sigma) \cap B_r(p))$ is nondecreasing on $(0, r_{\max})$ and approaches at least $\pi$ as $r \downarrow 0$ (equality for an embedded affine complex disk through $p$).

## Depends on

- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)
- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Proof depends on

- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), §4.3–4.4 (Monotonicity lemma for $J$-holomorphic curves).
- J.-C. Sikorav, *Some properties of holomorphic curves in almost complex manifolds*, Progr. Math. 117, Birkhäuser, 1994, Proposition 4.3.1, [doi:10.1007/978-3-0348-8508-9_6](https://doi.org/10.1007/978-3-0348-8508-9_6).
- M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347, [doi:10.1007/BF01388806](https://doi.org/10.1007/BF01388806), §1.4 (Isoperimetric and monotonicity inequalities).
