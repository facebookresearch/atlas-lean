# Changing the base point in a fibre conjugates the subgroup of a covering space

Let $X$ be a path-connected and locally path-connected space, let $x_0 \in X$, and let $p\colon \widetilde X \to X$ be a covering space with $\widetilde X$ path-connected. For $\tilde x \in p^{-1}(x_0)$ write $H_{\tilde x} = p_*\bigl(\pi_1(\widetilde X, \tilde x)\bigr) \subseteq \pi_1(X, x_0)$ for the image of the homomorphism induced by $p$. In $\pi_1(X, x_0)$ the product $[\alpha][\beta]$ is the class of the loop that runs through $\alpha$ and then through $\beta$, as in Hatcher; this is the reverse of the order on the [fundamental group](../homotopy-theory/fundamental-group.md) page.

1. Let $\tilde x_0, \tilde x_1 \in p^{-1}(x_0)$, let $\widetilde\gamma$ be a path in $\widetilde X$ from $\tilde x_0$ to $\tilde x_1$, and let $g \in \pi_1(X, x_0)$ be the class of the loop $p \circ \widetilde\gamma$. Then $H_{\tilde x_1} = g^{-1} H_{\tilde x_0}\, g$.
2. Let $\tilde x_0 \in p^{-1}(x_0)$ and $g \in \pi_1(X, x_0)$. If $\gamma$ is a loop at $x_0$ representing $g$ and $\widetilde\gamma$ is a path in $\widetilde X$ starting at $\tilde x_0$ with $p \circ \widetilde\gamma = \gamma$, then $\tilde x_1 = \widetilde\gamma(1)$ lies in $p^{-1}(x_0)$ and $H_{\tilde x_1} = g^{-1} H_{\tilde x_0}\, g$.

So, as $\tilde x$ runs through $p^{-1}(x_0)$, the subgroups $H_{\tilde x}$ run through all the conjugates of $H_{\tilde x_0}$.

## Depends on

- [Covering map](covering-map.md)
- [Conjugate subgroup](../../../GroupTheory/subgroup-embedding/polynormal-and-paranormal-subgroups/conj-subgroup.md)
- [Image subgroup of a group homomorphism](../../../GroupTheory/group-basics/homomorphism-image-subgroup.md)
- [The fundamental groupoid](../homotopy-theory/fundamental-groupoid.md): $\pi_1(X, x_0)$ is the group of its arrows from $x_0$ to itself, and a map induces homomorphisms of these groups.
- [Path in a topological space](../homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Fundamental group](../homotopy-theory/fundamental-group.md)
- [Homomorphism of fundamental groups induced by a map](../homotopy-theory/fundamental-group-map.md)
- [Path-connected space](../../general-topology/connectedness/path-connected-space.md)
- [Locally path-connected space](../../general-topology/connectedness/locally-path-connected-space.md)

## Proof depends on

- [Path lifting for covering maps](path-lifting.md): a path $\widetilde\gamma$ as in the second item exists for every loop $\gamma$ at $x_0$, so every conjugate of $H_{\tilde x_0}$ occurs.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), the author's online edition, §1.3, proof of Theorem 1.38, pp. 67–68; restated, under the hypotheses above, at the start of the proof of Proposition 1.39, p. 71.
