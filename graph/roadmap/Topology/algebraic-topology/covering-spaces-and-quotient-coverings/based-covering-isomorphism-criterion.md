# Based path-connected covering spaces with the same subgroup are isomorphic

Let $X$ be a path-connected and locally path-connected space and let $x_0 \in X$. Let $p_1\colon \widetilde X_1 \to X$ and $p_2\colon \widetilde X_2 \to X$ be covering spaces with $\widetilde X_1$ and $\widetilde X_2$ path-connected, and let $\tilde x_1 \in p_1^{-1}(x_0)$ and $\tilde x_2 \in p_2^{-1}(x_0)$. There is an [isomorphism of covering spaces](covering-space-isomorphism.md) $f\colon \widetilde X_1 \to \widetilde X_2$ with $f(\tilde x_1) = \tilde x_2$ if and only if

$$
p_{1*}\bigl(\pi_1(\widetilde X_1, \tilde x_1)\bigr) = p_{2*}\bigl(\pi_1(\widetilde X_2, \tilde x_2)\bigr),
$$

where $p_{i*}\colon \pi_1(\widetilde X_i, \tilde x_i) \to \pi_1(X, x_0)$ is the homomorphism induced by $p_i$.

## Depends on

- [Covering map](covering-map.md)
- [Isomorphism of covering spaces](covering-space-isomorphism.md)
- [Image subgroup of a group homomorphism](../../../GroupTheory/group-basics/homomorphism-image-subgroup.md)

## Proof depends on

- [A covering space of a locally path-connected space is locally path-connected](covering-of-locally-path-connected-space.md): the lifting criterion applies to $p_1$ and $p_2$ as maps from $\widetilde X_1$ and $\widetilde X_2$.
- [A sufficient condition for a unique based lift](lifting-criterion.md): it lifts $p_1$ through $p_2$ and $p_2$ through $p_1$, preserving the base points.
- [Unique lifting property of covering maps](unique-lifting.md): the two composites of the lifts fix a base point, so they are identities.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Cambridge University Press, 2002, §1.3, Proposition 1.37, p. 67.
