# Thom space of a real vector bundle over a compact base

Let $B$ be a compact Hausdorff space and $p\colon V\to B$ a real topological vector bundle whose fibres have finite dimension, with an inner product on every fibre $V_b$ such that $v\mapsto\langle v,v\rangle$ is continuous on the total space $V$. Let

$$
D(V)=\{v\in V:\|v\|\le1\},\qquad S(V)=\{v\in V:\|v\|=1\}
$$

be the unit disk bundle and the unit sphere bundle. The *Thom space* $\operatorname{Th}(V)=D(V)/S(V)$ is the quotient of $D(V)$ in which $S(V)$ becomes one point, the base point; if $S(V)$ is empty, then a disjoint base point is added to $D(V)$ instead.

The total space $V$ is locally compact and Hausdorff, and the map

$$
D(V)\longrightarrow V^+,\qquad v\longmapsto
\begin{cases}
v/\sqrt{1-\|v\|^2}, & \|v\|<1,\\
\infty, & \|v\|=1,
\end{cases}
$$

into the one-point compactification of $V$, based at $\infty$, induces a based homeomorphism $\operatorname{Th}(V)\cong V^+$. In particular the Thom space does not depend on the choice of the inner products, up to based homeomorphism.

## Depends on

- [One-point compactification based at infinity](../../../not-yet-classified/pointed-top-cat/one-point-pointed.md)

## Proof depends on

- [Collapse of the exterior of an open chart](../../../not-yet-classified/chart-collapse/collapse.md), for the open embedding $V\to D(V)$, $w\mapsto w/\sqrt{1+\|w\|^2}$
- [A continuous surjection from a compact space to a Hausdorff space is quotient](../../../compactness/maps-from-compact-to-hausdorff/quotient-map.md)
- [Fitting a compact neighbourhood inside a given one](../../../compactness/compact-neighbourhood-bases/fitting-a-compact-neighbourhood-inside-a-given-o.md), for the compactness of $D(V)$

## Expansion

The proof has two steps: the disk bundle over a compact base is compact, and $V^+$ is the quotient of $D(V)^+$ by the closed subset $S(V)\cup\{\infty\}$, through the collapse map of the open embedding of $V$ onto the open disk bundle.

## Related topics

- [Thom space of a complex vector bundle](../../complex-oriented-cohomology/thom-space.md): the same construction with a Hermitian metric, and its behaviour under adding a trivial line

## Sources

- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Annals of Mathematics Studies 76, Princeton University Press, 1974, §18: background for the Thom space as the quotient of the disk bundle by the sphere bundle.
- The comparison with the one-point compactification, with its proof, is derived here.
