# Bigon criterion for minimal position of curves

Two transverse essential simple closed curves $a$ and $b$ on a surface $S$ are in minimal position ($|a \cap b| = i([a], [b])$) if and only if they bound no embedded bigon (an embedded closed disk in $S$ whose boundary is the union of one subarc of $a$ and one subarc of $b$ meeting at two vertices).

**Theorem (Bigon Criterion — Farb–Margalit, Proposition 1.7).** Let $a$ and $b$ be two transverse essential simple closed curves on a connected orientable surface $S$ (possibly with boundary or punctures). Then $a$ and $b$ are in **minimal position** ($|a \cap b| = i([a], [b])$) if and only if $a$ and $b$ do not form a **bigon** in $S$ (an embedded closed disk $D \subseteq S$ with $\partial D = \gamma_a \cup \gamma_b$, where $\gamma_a \subseteq a$ and $\gamma_b \subseteq b$ are embedded arcs meeting only at their two shared endpoints).

Equivalently, whenever $|a \cap b| > i([a], [b])$, there exists an **innermost** embedded bigon $D$ whose interior is disjoint from $a \cup b$, and pushing $\gamma_a$ across $D$ past $\gamma_b$ strictly reduces $|a \cap b|$ by $2$ via an isotopy.

**Proof outline.** If $a$ and $b$ bound a bigon $D$, choosing an innermost bigon inside $D$ and isotoping one arc across it removes two intersection points, so $a$ and $b$ were not in minimal position. Conversely, suppose $|a \cap b| > i([a], [b])$ and equip $S$ with a complete constant-curvature metric ($\chi(S) \le 0$; the sphere cases are elementary). Lifting $a$ and $b$ to the universal cover $\widetilde{S}$ (isometric to $\mathbb{H}^2$ or $\mathbb{E}^2$), the geodesic representatives of each lift intersect at most once; therefore if $a$ and $b$ intersect more than minimally, two lifts $\tilde{a}$ and $\tilde{b}$ must intersect at least twice and bound a bigon in $\widetilde{S}$. An innermost bigon among all lifts of $a$ and $b$ in $\widetilde{S}$ has interior disjoint from all other lifts (in particular from its own deck translates), hence projects homeomorphically onto an embedded bigon in $S$ (Farb–Margalit, Proposition 1.7).

## Depends on

- [Geometric and algebraic intersection numbers on a surface](geometric-and-algebraic-intersection-numbers.md)
- [Classification of closed surfaces](../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md)

## Proof depends on

- [Geometric and algebraic intersection numbers on a surface](geometric-and-algebraic-intersection-numbers.md)

## Sources

- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 1, Section 1.2.4, Proposition 1.7.
