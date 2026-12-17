# Weinstein handle attachment and symplectic handlebody structure

Every critical point of a Weinstein Morse function on a $2n$-dimensional Weinstein domain has Morse index at most $n$ with an isotropic descending manifold, and conversely attaching a standard symplectic handle of index $k \le n$ along an isotropic sphere in the contact boundary extends the Weinstein structure.

Let $(W, \omega, Z, \phi)$ be a $2n$-dimensional Weinstein domain ($n \ge 1$) with contact boundary $(M = \partial W, \alpha = (\iota_Z\omega)|_M)$.

1. **Index bound and isotropic skeleton:** Every critical point $p \in \operatorname{Crit}(\phi)$ has Morse index $k = \operatorname{ind}(p) \le n$, and its stable (descending) manifold $W^s_p(Z)$ under the Liouville flow is an isotropic submanifold of $(W, \omega)$ of dimension $k$ (hence Legendrian when $k = n$). In particular, every Weinstein $2n$-manifold has the homotopy type of a CW complex of dimension at most $n$.

2. **Weinstein handle attachment (Weinstein 1991):** Let $S^{k-1} \subset (\partial W, \xi = \ker\alpha)$ be an embedded isotropic sphere of dimension $k - 1 \le n - 1$ equipped with a trivialization of its conformal symplectic normal bundle $\operatorname{CSN}(S^{k-1}) = \bigl((TS^{k-1})^{\perp_{d\alpha}} \cap \xi\bigr) / TS^{k-1}$ (empty data in the critical Legendrian case $k = n$, where framing is canonical via $T^*S^n$). Then attaching a smooth $k$-handle $D^k \times D^{2n-k}$ along $S^{k-1}$ admits a Weinstein structure $(W', \omega', Z', \phi')$ extending $(W, \omega, Z, \phi)$ with a single new index-$k$ critical point, inducing contact surgery on $\partial W$.

3. **Stein–Weinstein equivalence (Cieliebak–Eliashberg 2012):** Every Weinstein structure on a $2n$-manifold is Weinstein-homotopic to one induced by a Stein structure (a strictly plurisubharmonic exhausting function on a complex manifold), and conversely every finite-type Stein manifold carries a canonical Weinstein structure.

## Depends on

- [Lagrangian submanifolds and graphs of symplectomorphisms](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Weinstein's Lagrangian neighborhood theorem](../linear-and-local-symplectic-geometry/weinstein-lagrangian-neighborhood-theorem.md)
- [Legendrian submanifolds, Legendrian knots, and front/Lagrangian projections](legendrian-submanifolds-and-legendrian-knots.md)
- [Symplectization and contact-type hypersurfaces](symplectization-and-contact-type-hypersurfaces.md)
- [Liouville domains and Weinstein domains](liouville-domains-and-weinstein-domains.md)
- [Morse lemma](../../../differential-topology/morse-theory/morse-lemma.md)

## Proof depends on

- [Weinstein's Lagrangian neighborhood theorem](../linear-and-local-symplectic-geometry/weinstein-lagrangian-neighborhood-theorem.md)
- [Liouville domains and Weinstein domains](liouville-domains-and-weinstein-domains.md)
- [Morse lemma](../../../differential-topology/morse-theory/morse-lemma.md)

## Expansion

An expansion into modular steps separates:

- **Lyapunov-expanding bound at zeros of a Liouville vector field:** using $\mathcal L_Z \omega = \omega$ to prove that $W^s_p(Z)$ is $\omega$-isotropic (so $\dim W^s_p(Z) \le n$ by linear symplectic algebra);
- **Standard symplectic $k$-handle model in $(\mathbb R^{2n}, \omega_0)$:** explicit quadratic Liouville vector field and Morse function on $\mathbb R^k \times \mathbb R^k \times \mathbb R^{2n-2k}$ with index $k$ at the origin and convex upper/lower boundaries (Weinstein 1991, §3);
- **Isotropic neighborhood theorem in contact manifolds:** identifying a tubular neighborhood of an isotropic sphere $S^{k-1} \subset (\partial W, \alpha)$ with the attaching region of the standard Weinstein $k$-handle (Geiges, Theorem 6.2.2);
- **Stein–Weinstein homotopy correspondence** via $J$-convex smoothing and Eliashberg's $h$-principle for subcritical and critical handles (Cieliebak–Eliashberg, Chapter 13).

## Sources

- A. Weinstein, *Contact surgery and symplectic handlebodies*, Hokkaido Math. J. 20 (1991), 241–251, Theorem 3.1, [doi:10.14492/hokmj/1381413841](https://doi.org/10.14492/hokmj/1381413841).
- K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back: Symplectic Geometry of Affine Complex Manifolds*, AMS Colloquium Publications 59, American Mathematical Society, 2012, [doi:10.1090/coll/059](https://doi.org/10.1090/coll/059), Chapters 11–13 (Weinstein handlebodies and Stein–Weinstein equivalence, Theorem 13.5).
- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), Chapter 6, §6.2 (Contact surgery and Weinstein handles).
