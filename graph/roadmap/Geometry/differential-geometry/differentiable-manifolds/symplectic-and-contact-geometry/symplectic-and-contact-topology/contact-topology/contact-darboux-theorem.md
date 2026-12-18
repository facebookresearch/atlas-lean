# Contact Darboux theorem

Every contact form on a $(2n+1)$-dimensional manifold is locally strict-contactomorphic around any point to the standard contact form $dz - \sum_{i=1}^n y_i\,dx_i$ on $\mathbb R^{2n+1}$, so contact geometry has no local invariants.

Let $(M, \alpha)$ be a smooth $(2n+1)$-dimensional manifold ($n \ge 1$) equipped with a contact $1$-form $\alpha$, and let $p \in M$.

Then there exist an open neighborhood $U$ of $p$ in $M$ and a chart $\varphi : U \to V \subseteq \mathbb R^{2n+1}$ with coordinates $(z, x_1, \dots, x_n, y_1, \dots, y_n)$ and $\varphi(p) = 0$ such that on $U$,

$$
\alpha|_U = dz - \sum_{i=1}^n y_i\,dx_i = \varphi^* \alpha_{\mathrm{std}}.
$$

The proof chooses initial local coordinates matching $\alpha_p$, $d\alpha_p$, and $R_\alpha(p)$ with the standard model at $p$ (using a symplectic basis of $(\ker\alpha_p, d\alpha_p)$), interpolates $\alpha_t = (1-t)\alpha_0 + t\alpha_1$ on a small ball around $p$, and applies the relative contact Moser trick (requiring $X_t(p) = 0$) to obtain a local diffeomorphism fixing $p$ with $\psi^*\alpha_1 = \alpha_0$ strictly (with conformal factor identically $1$).

## Depends on

- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)
- [Existence, uniqueness, and invariance of the Reeb vector field](reeb-vector-field-existence-and-uniqueness.md)
- [Gray's stability theorem](gray-stability-theorem.md)
- [Linear Darboux theorem](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/exists-is-symplectic-basis.md)
- [Darboux's theorem](../../darboux-s-theorem/darboux.md)

## Proof depends on

- [Existence, uniqueness, and invariance of the Reeb vector field](reeb-vector-field-existence-and-uniqueness.md)
- [Gray's stability theorem](gray-stability-theorem.md)
- [Linear Darboux theorem](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/exists-is-symplectic-basis.md)

## Sources

- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), Theorem 2.5.1 (Contact Darboux theorem).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.5 (Darboux theorem for contact forms).
