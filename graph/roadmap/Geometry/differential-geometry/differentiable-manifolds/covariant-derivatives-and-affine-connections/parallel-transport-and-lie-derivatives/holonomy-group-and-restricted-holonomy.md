# Holonomy group and restricted holonomy group of a connection

The holonomy group $\operatorname{Hol}_p(\nabla)$ of a connection on a vector bundle is the group of parallel transports around piecewise smooth loops at $p$; the restricted holonomy group $\operatorname{Hol}^0_p(\nabla)$ uses only null-homotopic loops. Along a path from $p$ to $q$, parallel transport conjugates one onto the other.

Let $M$ be a connected, Hausdorff, second-countable smooth manifold without boundary, let $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, let $E \to M$ be a smooth $\mathbb{k}$-vector bundle of rank $r \ge 1$ with a connection $\nabla$, and let $p \in M$. A **piecewise smooth path** is a continuous $\gamma : [0, 1] \to M$ whose restrictions to the intervals of some finite partition of $[0, 1]$ are smooth; it is a **loop at $p$** if $\gamma(0) = \gamma(1) = p$. Write $P_\gamma : E_{\gamma(0)} \to E_{\gamma(1)}$ for parallel transport along $\gamma$ with respect to $\nabla$, a $\mathbb{k}$-linear isomorphism. The **holonomy group** and the **restricted holonomy group** of $\nabla$ at $p$ are

$$\operatorname{Hol}_p(\nabla) = \{P_\gamma : \gamma \text{ a piecewise smooth loop at } p\}, \qquad \operatorname{Hol}^0_p(\nabla) = \{P_\gamma : \gamma \text{ a null-homotopic piecewise smooth loop at } p\},$$

subsets of the general linear group $\operatorname{GL}(E_p)$ of $\mathbb{k}$-linear automorphisms of $E_p$. A loop is null-homotopic if it is homotopic to the constant loop through loops at $p$ (continuous homotopies suffice). They have the following properties.

1. **Groups.** Both are subgroups of $\operatorname{GL}(E_p)$: the constant loop gives the identity, the concatenation $\gamma * \delta$ (first $\gamma$, then $\delta$) gives $P_{\gamma * \delta} = P_\delta \circ P_\gamma$, and the reversed loop gives $P_\gamma^{-1}$. Moreover $\operatorname{Hol}^0_p(\nabla)$ is a normal subgroup of $\operatorname{Hol}_p(\nabla)$.
2. **Change of base point.** If $\sigma$ is a piecewise smooth path from $p$ to $q$, then $\operatorname{Hol}_q(\nabla) = P_\sigma \circ \operatorname{Hol}_p(\nabla) \circ P_\sigma^{-1}$ and $\operatorname{Hol}^0_q(\nabla) = P_\sigma \circ \operatorname{Hol}^0_p(\nabla) \circ P_\sigma^{-1}$. Since $M$ is connected, after choosing linear isomorphisms $E_p \cong \mathbb{k}^r$ both groups are therefore well defined up to conjugation in $\operatorname{GL}(r, \mathbb{k})$, independently of $p$.
3. **Metric connections.** If $\nabla$ is compatible with a smooth bundle metric $h$, then $\operatorname{Hol}_p(\nabla)$ lies in the orthogonal group $\operatorname{O}(E_p, h_p)$ when $\mathbb{k} = \mathbb{R}$ and in the unitary group $\operatorname{U}(E_p, h_p)$ when $\mathbb{k} = \mathbb{C}$.

For a Riemannian manifold $(M, g)$, the holonomy group of $(M, g)$ is that of its Levi-Civita connection on $TM$.

## Remarks

By a separate theorem, $\operatorname{Hol}^0_p(\nabla)$ is a connected Lie subgroup of $\operatorname{GL}(E_p)$, $\operatorname{Hol}_p(\nabla)$ is a Lie subgroup with identity component $\operatorname{Hol}^0_p(\nabla)$, and $\pi_1(M, p)$ maps onto the countable quotient $\operatorname{Hol}_p(\nabla) / \operatorname{Hol}^0_p(\nabla)$ (Kobayashi and Nomizu, Vol. I, Chapter II). Its proof needs the theorem that an arcwise-connected subgroup of a Lie group is a Lie subgroup; it is a prerequisite of the [Ambrose–Singer holonomy theorem](ambrose-singer-holonomy-theorem.md), whose expansion lists it.

## Depends on

- [Parallel transport along a curve in a vector bundle](parallel-transport-along-curve.md)

## Proof depends on

- [Parallel transport along a curve in a vector bundle](parallel-transport-along-curve.md)

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §14.2 and §15.7–15.8 (parallel transport around closed loops and its failure to return vectors to themselves).
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963, Chapter II (holonomy groups of connections in principal bundles, their Lie group structure and their dependence on the base point) and Chapter III (holonomy of linear connections).
- A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 10, Springer, 1987, Chapter 10 (holonomy groups).
- D. D. Joyce, *Compact Manifolds with Special Holonomy*, Oxford Mathematical Monographs, Oxford University Press, 2000, Chapter 2 (connections, curvature and holonomy groups).
