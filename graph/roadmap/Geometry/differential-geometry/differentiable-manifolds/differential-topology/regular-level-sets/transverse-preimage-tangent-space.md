# A transverse inverse image and its tangent spaces

Let $M$ and $N$ be Hausdorff, second-countable real smooth manifolds without boundary, of finite dimensions $m$ and $n$. Let $S\subseteq N$ be an embedded smooth submanifold without boundary of codimension $c$. Suppose $f:M\to N$ is smooth and transverse to $S$.

If $W=f^{-1}(S)$ is nonempty, it is an embedded smooth submanifold of $M$ of dimension $m-c$. For each $x\in W$, with $y=f(x)$, its tangent space is

$$
T_xW=\{v\in T_xM:df_x(v)\in T_yS\}.
$$

Here the differentials of the inclusions identify the tangent spaces of $W$ and $S$ with subspaces of the ambient tangent spaces. If $W$ is empty, there is no point at which to impose the transversality condition or compute a dimension.

## Depends on

- [Transversality to a submanifold](transversality-to-a-submanifold.md)
- [Smooth embeddings](../smooth-embeddings/smooth-embedding.md)
- [The differential at a point](../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)

## Proof depends on

- [Testing transversality in normal coordinates](normal-coordinate-test.md)
- [The regular part of a fibre](regular-part-of-a-fibre.md)
- [Tangent spaces of constant-rank fibres](constant-rank-fibres.md)

## Sources

- Frédéric Paulin, *Groupes et géométries*, Paris-Saclay and Institut Polytechnique de Paris, 2026–27, Proposition 0.4, p. 12 (submanifold and dimension) (not read; unverified).
- Eckhard Meinrenken, [*Lie Groupoids and Lie Algebroids*](https://www.math.utoronto.ca/mein/teaching/MAT1341_LieGroupoids/Groupoids.pdf#page=26), University of Toronto, Fall 2017, §4.8, Definition 4.17(b) and Remarks 4.18(c), pp. 26–27 (tangent formula at points of the inverse image).
