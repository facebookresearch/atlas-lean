# Holonomy group and restricted holonomy group of a connection

The holonomy group $\operatorname{Hol}_p(\nabla)$ of a connection on a vector bundle is the group of parallel transports around piecewise smooth loops at $p$; the restricted holonomy group $\operatorname{Hol}^0_p(\nabla)$ uses only null-homotopic loops. Along a path from $p$ to $q$, parallel transport conjugates the full holonomy group at $p$ onto the full group at $q$, and the restricted group at $p$ onto the restricted group at $q$.

Let $M$ be a connected, Hausdorff, second-countable smooth manifold without boundary, let $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, let $E \to M$ be a smooth $\mathbb{k}$-vector bundle of rank $r \ge 1$ with a connection $\nabla$, and let $p \in M$. A **piecewise smooth path** is a continuous $\gamma : [0, 1] \to M$ whose restrictions to the intervals of some finite partition of $[0, 1]$ are smooth; it is a **loop at $p$** if $\gamma(0) = \gamma(1) = p$. Write $P_\gamma : E_{\gamma(0)} \to E_{\gamma(1)}$ for parallel transport along $\gamma$ with respect to $\nabla$, a $\mathbb{k}$-linear isomorphism. The **holonomy group** and the **restricted holonomy group** of $\nabla$ at $p$ are

$$\operatorname{Hol}_p(\nabla) = \{P_\gamma : \gamma \text{ a piecewise smooth loop at } p\}, \qquad \operatorname{Hol}^0_p(\nabla) = \{P_\gamma : \gamma \text{ a null-homotopic piecewise smooth loop at } p\},$$

subsets of the general linear group $\operatorname{GL}(E_p)$ of $\mathbb{k}$-linear automorphisms of $E_p$. A loop is null-homotopic if it is homotopic to the constant loop through loops at $p$ (continuous homotopies suffice). They have the following properties.

1. **Groups.** Both $\operatorname{Hol}_p(\nabla)$ and $\operatorname{Hol}^0_p(\nabla)$ are subgroups of $\operatorname{GL}(E_p)$, with $P_{\gamma * \delta} = P_\delta \circ P_\gamma$ for concatenation $\gamma * \delta$ (first $\gamma$, then $\delta$), and $\operatorname{Hol}^0_p(\nabla)$ is a normal subgroup of $\operatorname{Hol}_p(\nabla)$.
2. **Change of base point.** If $\sigma$ is a piecewise smooth path from $p$ to $q$, then $\operatorname{Hol}_q(\nabla) = P_\sigma \circ \operatorname{Hol}_p(\nabla) \circ P_\sigma^{-1}$ and $\operatorname{Hol}^0_q(\nabla) = P_\sigma \circ \operatorname{Hol}^0_p(\nabla) \circ P_\sigma^{-1}$. For connected $M$, after choosing linear isomorphisms $E_p \cong \mathbb{k}^r$, both groups are well defined up to conjugation in $\operatorname{GL}(r, \mathbb{k})$, independently of $p$.
3. **Metric connections.** If $\nabla$ is compatible with a smooth bundle metric $h$, then $\operatorname{Hol}_p(\nabla)$ lies in the orthogonal group $\operatorname{O}(E_p, h_p)$ when $\mathbb{k} = \mathbb{R}$ and in the unitary group $\operatorname{U}(E_p, h_p)$ when $\mathbb{k} = \mathbb{C}$.

For a Riemannian manifold $(M, g)$, the holonomy group of $(M, g)$ is that of its Levi-Civita connection on $TM$.

## Remarks

The source's claims beyond the statement above. Joyce ([arXiv:math/0108088v1](https://arxiv.org/abs/math/0108088v1), §2.3, pp. 5–6) states that $\operatorname{Hol}_p(\nabla)$ is a Lie subgroup of $\operatorname{GL}(E_p)$ and is connected when $M$ is simply connected.

## Depends on

- [Parallel transport along a curve in a vector bundle](parallel-transport-along-curve.md)

## Proof depends on

- [Parallel transport along a curve in a vector bundle](parallel-transport-along-curve.md)

## Sources

- D. D. Joyce, "Lectures on Calabi–Yau and special Lagrangian geometry" ([arXiv:math/0108088v1](https://arxiv.org/abs/math/0108088v1)), §2.3, Definition 2.2, pp. 5–6.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §14.2 and §§15.7–15.8 (not read; unverified).
