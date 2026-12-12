# Ambrose–Singer holonomy theorem

The Lie algebra of the restricted holonomy group of a connection on a vector bundle over a connected manifold is spanned by the curvature endomorphisms at all points, each conjugated back to the base point by parallel transport along a piecewise smooth path; in particular the connection is flat exactly when its restricted holonomy is trivial.

Let $M$ be a connected, Hausdorff, second-countable smooth manifold without boundary, let $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, let $E \to M$ be a smooth $\mathbb{k}$-vector bundle of rank $r \ge 1$ with a smooth connection $\nabla$, and let $p \in M$. The curvature of $\nabla$ is the smooth $\operatorname{End}(E)$-valued $2$-form $F$ with

$$F(X, Y) s = \nabla_X \nabla_Y s - \nabla_Y \nabla_X s - \nabla_{[X, Y]} s$$

for smooth vector fields $X, Y$ and smooth sections $s$; its value $F_q(u, v) \in \operatorname{End}_{\mathbb{k}}(E_q)$ at $q \in M$ depends only on $u, v \in T_q M$. For a piecewise smooth path $\sigma$ from $p$ to $q$, let $P_\sigma : E_p \to E_q$ be parallel transport along $\sigma$, and let $\mathfrak{hol}_p(\nabla) \subseteq \operatorname{End}_{\mathbb{k}}(E_p)$ be the Lie algebra of the restricted holonomy group $\operatorname{Hol}^0_p(\nabla)$. Then

$$\mathfrak{hol}_p(\nabla) = \operatorname{span}_{\mathbb{R}} \bigl\{ P_\sigma^{-1} \circ F_q(u, v) \circ P_\sigma : q \in M, \ \sigma \text{ a piecewise smooth path from } p \text{ to } q, \ u, v \in T_q M \bigr\}.$$

In particular, $\operatorname{Hol}^0_p(\nabla)$ is the trivial group if and only if $F = 0$ on all of $M$; if moreover $M$ is simply connected, $\operatorname{Hol}_p(\nabla)$ is trivial if and only if $F = 0$.

## Depends on

- [Holonomy group and restricted holonomy group of a connection](holonomy-group-and-restricted-holonomy.md)
- [Parallel transport along a curve in a vector bundle](parallel-transport-along-curve.md)
- [Curvature two-form and Bianchi identity of a bundle connection](../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/curvature-two-form-and-bianchi-identity.md)

## Proof depends on

- [Holonomy group and restricted holonomy group of a connection](holonomy-group-and-restricted-holonomy.md)
- [Parallel transport along a curve in a vector bundle](parallel-transport-along-curve.md)
- [Curvature two-form and Bianchi identity of a bundle connection](../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/curvature-two-form-and-bianchi-identity.md)
- [Principal G-bundle and connection one-form](../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/principal-bundle-and-connection-form.md)
- [Lie group](../../lie-groups/lie-group.md)

## Expansion

This node is to be broken down. A complete expansion needs the following prerequisites, each as its own page.

1. **Frame bundle and principal connections.** The frame bundle $\operatorname{GL}(E) \to M$ as a principal $\operatorname{GL}(r, \mathbb{k})$-bundle, and the bijection between connections on $E$ and principal connection one-forms on $\operatorname{GL}(E)$, under which parallel transport on $E$ corresponds to horizontal lifts of paths and the curvature $F$ corresponds to the curvature two-form $\Omega = d\omega + \frac{1}{2}[\omega, \omega]$ of the principal connection.
2. **Lie group structure of holonomy.** Lie subgroups of a Lie group and their Lie algebras, and the theorem that an arcwise-connected subgroup of a Lie group is a Lie subgroup. Applied to $\operatorname{Hol}^0_p(\nabla)$, it shows that $\operatorname{Hol}^0_p(\nabla)$ is a connected Lie subgroup of $\operatorname{GL}(E_p)$ and that $\operatorname{Hol}_p(\nabla)$ is a Lie subgroup with identity component $\operatorname{Hol}^0_p(\nabla)$, so that the Lie algebra $\mathfrak{hol}_p(\nabla)$ in the statement is defined. This theorem belongs on its own page, next to the definition of the holonomy groups.
3. **Frobenius theorem.** Integral manifolds of involutive distributions, and maximal integral manifolds.
4. **Reduction theorem.** For a frame $u$ over $p$, the holonomy bundle $P(u)$ of all frames joined to $u$ by horizontal curves is a principal subbundle with structure group $\operatorname{Hol}_u$, and the connection reduces to it.
5. **The holonomy theorem itself.** The distribution on $P(u)$ spanned by horizontal vectors and the fundamental vector fields of the values $\Omega_v(X, Y)$, $v \in P(u)$, is involutive by the structure equation; its integral manifold through $u$ is $P(u)$, so its vertical part is the Lie algebra of $\operatorname{Hol}_u$. Translating back to $E$ gives the span in the statement, with $P_\sigma^{-1} \circ F_q(u, v) \circ P_\sigma$ corresponding to $\Omega$ at the endpoint of the horizontal lift of $\sigma$.
6. **Flatness corollary.** Triviality of $\mathfrak{hol}_p(\nabla)$ forces $\operatorname{Hol}^0_p(\nabla)$ to be trivial because it is connected.

## Sources

- W. Ambrose and I. M. Singer, "A theorem on holonomy", *Transactions of the American Mathematical Society* 75 (1953), 428–443.
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963, Chapter II (the reduction theorem and the holonomy theorem of Ambrose and Singer) and Chapter III (the case of linear connections).
- D. D. Joyce, *Compact Manifolds with Special Holonomy*, Oxford Mathematical Monographs, Oxford University Press, 2000, Chapter 2 (the Ambrose–Singer holonomy theorem for vector bundles).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §14.2 and §15.8 (curvature as the infinitesimal failure of parallel transport around small loops).
