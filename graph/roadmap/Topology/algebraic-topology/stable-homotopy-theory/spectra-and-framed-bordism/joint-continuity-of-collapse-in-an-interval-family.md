# Joint continuity of collapse in an interval family

Let $U$ and $X$ be locally compact Hausdorff spaces and let $I=[0,1]$. Suppose the map

$$
E\colon U\times I\longrightarrow X\times I,\qquad E(u,t)=(e_t(u),t),
$$

is an open embedding, that is, a homeomorphism onto an open subspace of $X\times I$.
The hypothesis concerns the whole map $E$, with the interval given its subspace topology.

Write $X^+$ and $U^+$ for the one-point compactifications based at $\infty$. The added
point is isolated for a compact space and is the only point for the empty space. For an
open embedding $e\colon U\to X$, the collapse $c_e\colon X^+\to U^+$ extends the inverse
on $e(U)$ by $\infty$ everywhere else, including at $\infty$.

Then every $e_t\colon U\to X$ is an open embedding and the map

$$
C\colon X^+\times I\longrightarrow U^+,\qquad C(x,t)=c_{e_t}(x),
$$

is jointly continuous. It satisfies $C(\infty,t)=\infty$ for every $t\in I$ and gives a
based homotopy from $c_{e_0}$ to $c_{e_1}$.

## Depends on

- [Local compactness](../../../compactness/compact-neighbourhood-bases/fitting-a-compact-neighbourhood-inside-a-given-o.md) and [Hausdorff separation](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [One-point compactification based at infinity](../../../not-yet-classified/pointed-top-cat/one-point-pointed.md) and [its open sets](../../../compactness/one-point-compactification/open-sets-after-adjoining-infinity.md)
- [Extension by infinity off a domain](../../../not-yet-classified/partial-proper-map/open-proper-extension-fun.md)
- [Homotopy relative to a subset](../../homotopy-theory/higher-homotopy-groups/homotopy-relative-subset.md) for the singleton $\{\infty\}$, with the factors exchanged

## Proof depends on

- [The continuous image of a compact space is compact](../../../compactness/compact-image.md)
- [A compact subset of a Hausdorff space is closed](../../../general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)
- [Continuity of extension by infinity for an open-domain proper map](../../../not-yet-classified/partial-proper-map/open-proper-extension-fun-continuous.md)
- [Properness of projection along a compact factor](proper-compact-projection.md) for $U\times I\to U$, after exchanging the factors

## Sources

- The statement is derived here.
