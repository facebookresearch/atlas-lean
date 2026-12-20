# Chern’s angular form on the unit tangent bundle

Let $M$ be a compact oriented smooth Riemannian manifold without boundary, of dimension $n=2m\ge 2$. Write $SM$ for its unit tangent bundle and $q(x,v)=x$ for the projection to $M$.

For each positively oriented smooth orthonormal frame $(e_1,\ldots,e_n)$ on an open set $U\subseteq M$, write $v=\sum_i u_i(x,v)e_i(x)$ for $(x,v)\in q^{-1}(U)$. Give $SM$ the smooth structure defined by the local trivializations

$$
q^{-1}(U)\longrightarrow U\times S^{n-1},\qquad
(x,v)\longmapsto (x,(u_1(x,v),\ldots,u_n(x,v))).
$$

The charts are these maps followed by product charts of $U$ and $S^{n-1}$. In each trivialization the smooth projection $q$ is $(x,u)\mapsto x$.

Chern’s angular form $\Pi$ is a smooth real $(n-1)$-form on $SM$. Use row indices for the Levi-Civita connection and curvature in the frame above:

$$
\nabla e_i=\sum_{j=1}^n \omega_{ij}e_j,\qquad
R_{ij}=d\omega_{ij}-\sum_{a=1}^n\omega_{ia}\wedge\omega_{aj}.
$$

On $q^{-1}(U)$ put

$$
\theta_i=du_i+\sum_{j=1}^n u_j q^*\omega_{ji}.
$$

For $0\le k\le m-1$, alternate over all permutations $\sigma$ of $1,\ldots,n$, writing $i_a=\sigma(a)$ in each summand:

$$
\Phi_k=\sum_{\sigma\in S_n}\operatorname{sgn}(\sigma)\,u_{i_1}
\left(\bigwedge_{a=2}^{n-2k}\theta_{i_a}\right)\wedge
\left(\bigwedge_{b=m-k+1}^{m} q^*R_{i_{2b-1},i_{2b}}\right).
$$

The wedge products run in increasing order of $a$ and $b$, with empty product $1$.

Give $S^{n-1}\subset\mathbb R^n$ the round metric induced by the Euclidean inner product and the boundary orientation of the unit ball, outward normal first. Its volume form $d\sigma$ takes value $1$ on every positively oriented orthonormal tangent frame. The area constant in the angular form is

$$
c_{n-1}=\int_{S^{n-1}}d\sigma.
$$

For an integer $r\ge 0$, $r!!$ is the product of the positive integers at most $r$ of the same parity as $r$, with $0!!=1$. The local expression for $\Pi$ is

$$
\Pi=\frac{1}{(n-2)!!\,c_{n-1}}
\sum_{k=0}^{m-1}\frac{(-1)^k\Phi_k}{2^k k!\,(n-2k-1)!!}.
$$

## Remarks

The source's claims beyond the statement above.

Each $\Phi_k$ is invariant under changes of positively oriented orthonormal frame (Zhaohu Nie, [*On Sha's secondary Chern-Euler class*](https://arxiv.org/abs/0901.2611v2), arXiv:0901.2611v2 (2010), §2, p. 4, paragraph following (2.6)).

## Depends on

- [Unit tangent bundle](../../../riemannian-geometry/geodesic-flow/unit-tangent-bundle.md)
- [Unit sphere as a smooth manifold](../../../standard-examples/spheres-as-smooth-manifolds/the-unit-sphere-is-an-analytic-manifold.md)
- [Round sphere metric](../../../riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md)
- [Outward-first boundary orientation](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/outward-first-boundary-orientation.md)
- [Product charts on manifolds](../../../smooth-structures/smooth-manifold/product-of-two-manifolds.md)
- [Smooth maps between manifolds](../../../smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md)
- [Smooth local frames](../../smooth-sections-and-local-frames/smooth-section-of-a-vector-bundle/local-frame-on-a-set.md)
- [Levi-Civita connection](../../../riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Connection and curvature matrices](curvature-two-form-and-bianchi-identity.md)
- [Exterior derivative, wedge product and pullback](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)
- [Integration of a top form](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Change of frame for curvature](curvature-two-form-and-bianchi-identity.md)

## Expansion

Give a separate lemma on the compatibility of the local expressions for $\Phi_k$ on overlapping frame domains.

## Sources

- Liviu I. Nicolaescu, [*Lectures on the Geometry of Manifolds*](https://academicweb.nd.edu/~lnicolae/Lectures.pdf), 21 February 2026 version, Proposition 2.2.59, p. 63, §3.4, p. 121, Example 4.1.4, p. 143, and proof of Lemma 8.3.18, p. 374 (oriented volume, round metric and sphere area).
- Zhaohu Nie, [*On Sha's secondary Chern-Euler class*](https://arxiv.org/abs/0901.2611v2), arXiv:0901.2611v2 (2010), §2, pp. 3–4, (2.1)–(2.6). The arXiv listing, read 2026-12-20, reports acceptance by the Canadian Mathematical Bulletin.
- Yin Li, [*The Gauss-Bonnet-Chern Theorem on Riemannian Manifolds*](https://arxiv.org/abs/1111.4972v4), arXiv:1111.4972v4 (2011), survey, §2.2, p. 7, local product description preceding Definition 2.2.2, and §3.2, p. 12, sphere-bundle projection.
